# Clockwing for Visual Studio Code

Write Clockwing programs (`.cw`), their unit tests (`.cwt`), timed call sequences (`.cwr`), ordered source projects (`.cwp`) and deployment descriptions (`.cws`). The extension contributes highlighting, comments, bracket pairs, indentation rules and snippets. Type `fn`, `fnsized`, `map`, `for`, `while`, `state`, `step`, `match`, `matchcase`, `ensures`, `entry`, `accept` or `test` and use the editor's snippet completion.

Download the VSIX from [Clockwing releases](https://github.com/Ox24/clockwing/releases). In the Extensions view, select **Install from VSIX**. The extension contains no executable code. It does not install a compiler, run a program or check a proof.

Use the [language guide](https://ox24.github.io/clockwing/) to run, test and verify programs. Clockwing is a research preview for offline evaluation. Keep experiments isolated from live equipment.

The `fnsized` snippet declares one function for several buffer lengths. Run `clockwing inspect FILE` for the concrete signatures, source locations, storage, operation counts and sample calls. Run `clockwing verify FILE` to check every definition, including sizes outside the deployment.

Use `module` to define a public function and `import` to give it a local name. Helpers inside a module stay private unless declared with `export fn`. The [module example](https://ox24.github.io/clockwing/editor.html?example=features&panel=functions) calls two functions named `measure`. Run the check and proof tasks on their `.cwp` project.

The `accept` snippet creates a test call that must succeed. It does not specify a return value. Use `expect` for an exact value. [Save a counterexample](https://github.com/Ox24/clockwing/tree/main/projects/window) with `clockwing explore FILE --save-case NEW.cwt` and replay it with `clockwing test FILE NEW.cwt`.

The `shared` snippet inserts a pure function. To follow its register assignment, use `clockwing ir FILE --slots` or open the [register example](https://ox24.github.io/clockwing/editor.html?example=pulse&panel=ir).

## Compiler diagnostics

Install the native Clockwing kit and place `clockwing` on the path used by VS Code. For proof checking also install the Lean and Z3 versions listed in the [build instructions](https://github.com/Ox24/clockwing#build-and-reproduce).

In a trusted workspace add these tasks to `.vscode/tasks.json`. Save the active structured `.cw` module or `.cwp` project. Select **Tasks: Run Task** and choose **Clockwing check**. The `$clockwing` problem matcher reads compiler diagnostics in the terminal. Use **Problems** to visit the original file and position. For a project, run the task on its manifest so earlier declarations are in scope.

```json
{
  "version": "2.0.0",
  "tasks": [
    {
      "label": "Clockwing check",
      "type": "process",
      "command": "clockwing",
      "args": [
        "check",
        "${file}"
      ],
      "group": "build",
      "problemMatcher": "$clockwing"
    },
    {
      "label": "Clockwing verify",
      "type": "process",
      "command": "clockwing",
      "args": [
        "verify",
        "${file}"
      ],
      "group": "test",
      "problemMatcher": "$clockwing"
    }
  ]
}
```

The check task covers names, types, storage and control-flow bounds. The verify task asks for the functional proof of every definition. Neither task uses a host profile. Time and binary checks have their own [commands](https://github.com/Ox24/clockwing/blob/main/docs/verification.md).

## Building locally

Run `vsce package --no-dependencies --skip-license` here with `@vscode/vsce` 4.1.1. This packages the editor files only. The repository has no license grant.
