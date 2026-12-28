const fs = require("fs");
const built = new Function("input", fs.readFileSync("BUILD.js", "utf8"))(fs.readFileSync("BUILD_INPUT.json", "utf8"));
const out = JSON.parse(built);
for (const [name, raw] of Object.entries(out.files)) if (fs.readFileSync(name, "utf8") !== raw) throw new Error("Build mismatch: " + name);
const report = new Function("input", fs.readFileSync("AUTHOR_CHECKER.js", "utf8"))(fs.readFileSync("AUTHOR_INPUT.json", "utf8"));
if (report !== fs.readFileSync("AUTHOR_REPORT.json", "utf8")) throw new Error("Whole author report mismatch");
process.stdout.write(report);
