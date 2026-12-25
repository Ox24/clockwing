# Editing Clockwing

[Download the VSIX](https://github.com/Ox24/clockwing/releases/download/v0.8.10/clockwing-0.8.10-vscode.vsix) or copy the [extension directory](vscode) into a development editor profile. It is declarative. It adds syntax highlighting, comment and bracket rules, snippets and a [compiler problem matcher](vscode/README.md#compiler-diagnostics). Use the same CLI for building and checking code in any editor.

Use the `module` and `import` snippets to publish a function or call one by a local name. [Open a project](https://ox24.github.io/clockwing/editor.html?example=features&panel=functions) with matching public and private names in two source files. The browser lists the exports by module and jumps to each declaration. For multi-file programs, check the project manifest as a unit.

The `fold` snippet inserts `fold x in xs with total: i32 = 0 { total + x }`. A [browser trace](https://ox24.github.io/clockwing/editor.html?example=decimal&panel=trace) shows the initial value and each update. The grammar recognizes `fold` in a binder and still highlights `fold(x)` as a function call.

The `restart` snippet creates `let token = step collect(byte) restart if first;` with editable names. Try it in the [streaming decoder](../projects/decoder). In the [browser trace](https://ox24.github.io/clockwing/editor.html?example=parallel&panel=trace), `restart` marks a cell initialized for this call and `reset` records a failed activation.

The `shared` snippet creates a pure helper. The modifier is highlighted in `shared fn` and `export shared fn`. Inspect the resulting [register assignment](../docs/sharing.md) in the editor or with `clockwing ir FILE --slots`.

Use the `invariant` snippet after the [state declarations](../docs/invariants.md). It inserts `invariant { active != 2 }` with an editable predicate. Elsewhere `invariant` remains available as a name.

The `history` snippet adds a limit on the number of earlier calls that can affect returned fields. Try the [delay line](../projects/delay) or [recovery after a reset](../projects/restart). The editor and extension distinguish the clause from a function named `history`.

To reproduce an error, use `clockwing explore FILE --save-case NEW.cwt`. Open the saved file and run `clockwing test FILE NEW.cwt`. The [example](../projects/window) explains how to complement the generated `accept` calls with explicit `expect` values.

The [problem matcher reference](https://code.visualstudio.com/api/references/contribution-points#contributes.problemMatchers) describes how VS Code uses the file, line, column and message from the first line of a diagnostic. Tests exercise that mapping with an absolute path, including a Windows drive letter and spaces. The [VS Code syntax guide](https://code.visualstudio.com/api/language-extensions/syntax-highlight-guide) describes the TextMate scopes. The optional tokenizer check uses `vscode-textmate` 9.4.1 and `vscode-oniguruma` 2.0.1. Install them with `@vscode/vsce` 4.1.1 in a temporary directory, add that directory's `node_modules` to `NODE_PATH`, and put its `node_modules/.bin` on `PATH`.

```sh
node tools/test_editor.cjs
mkdir -p dist
(cd editors/vscode && vsce package --no-dependencies --skip-license --out ../../dist/clockwing-editor.vsix)
```

To include the standalone extension in release checksums, pass `--editor dist/clockwing-editor.vsix` to `tools/package.py`. The packager compares the extension files with the release revision. No npm dependencies enter the compiler, workbench or extension.
