# Clockwing for Visual Studio Code

Write Clockwing programs (`.cw`), their unit tests (`.cwt`), timed call sequences (`.cwr`), ordered source projects (`.cwp`) and deployment descriptions (`.cws`). The extension contributes highlighting, comments, bracket pairs, indentation rules and snippets. Type `fn`, `for`, `while`, `state`, `step`, `match`, `ensures`, `entry` or `test` and use the editor's snippet completion.

Download the VSIX from [Clockwing releases](https://github.com/Ox24/clockwing/releases). In the Extensions view, select **Install from VSIX**. The extension contains no executable code. It does not install a compiler, run a program or check a proof.

Use the [language guide](https://ox24.github.io/clockwing/) to run, test and verify programs. Clockwing is a research preview for offline evaluation. Keep experiments isolated from live equipment.

## Building locally

Run `vsce package --no-dependencies --skip-license` here with `@vscode/vsce` 4.1.1. This packages the editor files only. The repository has no license grant.
