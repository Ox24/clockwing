"use strict";
// Highlight for display only. All parsing, checking and evaluation use the compiler.
const ClockwingSyntax = (() => {
  const kw = new Set("fn type const enum struct let state var if else for in while limit break continue return match step entry every sporadic deadline fresh fallback test source".split(" "));
  const spec = new Set("ensures requires assert expect accept refuse result after budget ops all any sum".split(" "));
  const ty = new Set("i8 i16 i32 u8 u16 int bool".split(" "));
  const re = /\/\/[^\n]*|#[^\n]*|\b[A-Za-z_][A-Za-z0-9_]*\b|\d+(?:us|ms|s)?/g;
  function color(word, tail) {
    if (word[0] === "/" || word[0] === "#") return "note-code";
    if (/^\d/.test(word) || word === "true" || word === "false") return "num";
    if (/^(?:module|export|import|as)$/.test(word) && /^\s+[A-Za-z]/.test(tail)) return "kw";
    if (word === "restart" && /^\s+if\b/.test(tail)) return "kw";
    if (word === "shared" && /^\s+fn\b/.test(tail)) return "kw";
    if (word === "with" && /^\s+[A-Za-z][A-Za-z0-9_]*\s*:/.test(tail)) return "kw";
    if (kw.has(word) || ((word === "map" || word === "fold") && /^\s+[A-Za-z][A-Za-z0-9_]*\s+in\b/.test(tail))) return "kw";
    const callable=/^\s*(?:\[[^\]\n]*\]\s*)?\(/.test(tail);
    if (word === "invariant" && /^\s*\{/.test(tail)) return "spec";
    if (word === "history" && /^\s+[\dA-Za-z_(]/.test(tail) && !/^\s+(?:in|as|else)\b/.test(tail)) return "spec";
    if (spec.has(word) && !(/^(?:sum|all|any)$/.test(word) && callable)) return "spec";
    if (ty.has(word) || /^[A-Z]/.test(word)) return "ty";
    return callable ? "function" : "";
  }
  function draw(node, source, highlight = 0) {
    const fragment = document.createDocumentFragment();
    const lines=source.split("\n");
    for (let index=0; index<lines.length; ++index) {
      const row = lines[index];
      const dest = index+1 === highlight ? document.createElement("span") : fragment;
      if (dest !== fragment) dest.className="hl";
      let at = 0;
      for (const match of row.matchAll(re)) {
        const word = match[0], end = match.index+word.length;
        const cls=color(word, row.slice(end,end+64));
        if (!cls) continue;
        if (match.index > at) dest.append(row.slice(at,match.index));
        const el=document.createElement("span");
        el.className=cls;
        el.textContent=word;
        dest.append(el);
        at=end;
      }
      if (at<row.length) dest.append(row.slice(at));
      if (dest!==fragment) fragment.append(dest);
      if (index!==lines.length-1) fragment.append("\n");
    }
    node.replaceChildren(fragment);
  }
  return {draw};
})();
