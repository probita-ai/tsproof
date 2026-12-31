# JSON report

`tsproof check src --json` prints one object. `schema` is `1`, and it goes up only if a field is removed or changes meaning. New fields can appear at any time, so ignore ones you don't know.

```jsonc
{
  "schema": 1,
  "solver": "z3-solver 5.5.0",  // the solver that ran
  "ok": false,                 // true only if everything is proved
  "functions": [{
    "name": "max",             // "Class.method" for methods
    "file": "/project/src/max.ts", "line": 4, "column": 20,
    "kind": "code",            // or "spec"
    "status": "failed",
    "terminates": true,        // proved to always end
    "goals": [{
      "kind": "ensures",       // see the table in agents.md
      "message": "r >= a && r >= b",
      "file": "/project/src/max.ts", "line": 6, "column": 18,
      "status": "failed",      // "proved", "failed" or "unknown"
      "returnLine": 8,         // the return this is about
      "counterexample": [{ "label": "a", "value": "-1" }, { "label": "b", "value": "0" }, { "label": "result", "value": "-1" }],
      "concrete": true,        // false if the values may not be reachable
      "inputs": [{ "label": "a", "source": "-1" }, { "label": "b", "source": "0" }],
      "hint": "These inputs break the promise. …",
      "detail": "solver timed out",  // only when status is "unknown", or the second solver disagrees
      "second": "proved"       // with --second, for goals Z3 proved: "proved", "unknown" or "disagrees"
    }],
    "reliesOn": [],            // unverified functions this proof depends on
    "assumptions": [],         // each assume(…) and each use of isEqual(…) in code, with its position and text
    "error": { "message": "…", "file": "…", "line": 1, "column": 1 }  // only when unsupported
  }],
  "errors": [],                // problems that stopped the run, such as type errors
  "files": ["/project/src/max.ts"],
  "unchecked": []              // top-level functions with no contract
}
```

`status` of a function is one of:

| Value | Meaning |
| --- | --- |
| `verified` | Every goal is proved |
| `conditional` | Every goal is proved, but it relies on a function that is not verified |
| `failed` | At least one goal is not proved |
| `unsupported` | It uses something outside the supported subset |
| `trusted` | Marked `trusted()`, so its body was not checked |

In `counterexample`, long arrays are cut to 8 items. `inputs` has each parameter in full, as JavaScript source, and is present only when `concrete` is true and the value could be written out.

The process exits with 0 if `ok`, 1 if something is not proved, and 2 if it could not run.
