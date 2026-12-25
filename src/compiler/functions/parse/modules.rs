//! Source-level library scopes. Only call targets are resolved here. A
//! field, binder, local value, comment or byte offset is never rewritten.
use super::*;

impl Reader<'_> {
    /// An import binds one spelling in just this scope. All candidates
    /// must come from an earlier, complete module. This rejects cycles
    /// without depending on the order in which the host opened its files.
    pub(super) fn import_function(&mut self) -> Check<()> {
        let start = self.focus();
        let owner = self.name()?;
        self.want(".")?;
        let at = self.focus();
        let local = self.name()?;
        let full = format!("{owner}.{local}");
        if !self.module.scope.modules.contains(&owner) {
            return Err(start.annotate(1, format!(
                "import requires an earlier module '{owner}' — missing, forward and cyclic imports are not allowed"
            )));
        }
        if !self.module.scope.exports.contains(&full) {
            return Err(at.annotate(1, self.module.unavailable(&full)));
        }
        let (alias, site) = if self.eat("as") {
            let site = self.focus();
            (self.name()?, site)
        } else {
            (local, at)
        };
        if self.module.declared(&alias) {
            return Err(site.annotate(
                1,
                format!("conflicting import '{alias}' — use 'import {full} as anotherName;'"),
            ));
        }
        self.want(";")?;
        self.module.scope.bindings.insert(alias, full);
        Ok(())
    }

    pub(super) fn library(&mut self) -> Check<()> {
        let at = self.focus();
        let owner = self.name()?;
        if !self.module.scope.bindings.is_empty()
            || self.module.functions.iter().any(|f| !f.name.contains('.'))
        {
            return Err(at.annotate(
                1,
                "declare modules before top-level imports and functions".into(),
            ));
        }
        if self.module.scope.modules.contains(&owner) {
            return Err(at.annotate(1, format!("duplicate module '{owner}'")));
        }
        if self.module.scope.modules.len() >= 16 {
            return Err(at.annotate(1, "more than 16 named modules".into()));
        }
        self.want("{")?;
        let mut count = 0;
        let mut exports = Vec::new();
        // Keep this module out of the import table until it is complete.
        while !self.eat("}") {
            count += 1;
            if count > 128 {
                return Err("module exceeds 128 declarations".into());
            }
            if self.eat("import") {
                self.import_function()?;
                continue;
            }
            let line = self.line();
            let public = self.eat("export");
            let shared = self.eat("shared");
            if !self.eat("fn") {
                return Err("expected an import, fn, export fn or '}' in a module".into());
            }
            let local = self.peek().to_owned();
            self.definition(line, Some(&owner), shared)?;
            let full = format!("{owner}.{local}");
            self.module.scope.bindings.insert(local, full.clone());
            if public {
                exports.push(full);
            }
        }
        if exports.is_empty() {
            return Err(at.annotate(
                1,
                format!("module '{owner}' needs at least one 'export fn'"),
            ));
        }
        self.module.scope.bindings.clear();
        self.module.scope.modules.insert(owner);
        self.module.scope.exports.extend(exports);
        Ok(())
    }
}
