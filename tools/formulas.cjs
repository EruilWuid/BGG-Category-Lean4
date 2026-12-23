// Use precisely the KaTeX bundled by the locked Verso renderer. No npm install or network requests.
"use strict";
const path = require("node:path");
const fs = require("node:fs");
const [asset, input, output] = process.argv.slice(2);
if (!asset || !input || !output) throw new Error("Usage: node formulas.cjs katex.js input.json output.json");
const katex = require(path.resolve(asset));
const requests = JSON.parse(fs.readFileSync(input, "utf8"));
const result = Object.create(null);
const errors = [];
for (const [section, display, math] of requests) {
  const key = (display ? "D" : "I") + math;
  if (Object.hasOwn(result, key)) continue;
  try {
    result[key] = katex.renderToString(math, {
      displayMode: display, throwOnError: true, trust: false, strict: "error", output: "htmlAndMathml"
    });
    if (result[key].includes("katex-error")) throw new Error("Invalid formula");
  } catch (e) {
    errors.push([section, math, String(e.message)]);
  }
}
if (errors.length) {
  for (const [section, math, reason] of errors) console.error("Section", section, math, "\n", reason);
  throw new Error(errors.length + " invalid mathematical expressions");
}
fs.writeFileSync(output, JSON.stringify(result), "utf8");
console.log("KaTeX", katex.version, "checked", requests.length,
            "expressions and rendered", Object.keys(result).length, "distinct formulas.");
