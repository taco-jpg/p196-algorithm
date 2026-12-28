import fs from "node:fs";
import crypto from "node:crypto";
const read = p => fs.readFileSync(new URL(p, import.meta.url), "utf8");
const pin = s => ({ bytes: Buffer.byteLength(s), sha256: crypto.createHash("sha256").update(s).digest("hex"), git_blob: crypto.createHash("sha1").update("blob " + Buffer.byteLength(s) + "\\0".replace("\\0", "\0")).update(s).digest("hex") });
const inputRaw = read("./INPUT.json");
const checker = read("./check.js");
const expected = read("./REPORT.json");
for (const [s,p] of [[inputRaw,{"bytes":272241,"sha256":"c8ba86f402ab958f37d35207c10651cf70db31342009bd8b5e530a6e852088ef","git_blob":"46d5225f57316b05fc17fc8f2e1c1d3538bddf3e"}],[checker,{"bytes":24558,"sha256":"1c199c6f4feaf7f04d472e1da4901ec812692b96164a9aff3307fbdb12c006c6","git_blob":"3dab50a0c9efb76627cae46d689cd33c31dc43f5"}],[expected,{"bytes":90443,"sha256":"bd006eefa8d1fb9ca3f75cf697cdc0c6e996304ccb9cc0313c1b94daab02ad7e","git_blob":"d06bd729b445f520c52847ca69979b0025fd6e4c"}]]) {
 if (JSON.stringify(pin(s)) !== JSON.stringify(p)) throw new Error("Exact input/checker/report pin mismatch");
}
const input = JSON.parse(inputRaw);
const first = new Function("input", checker)(input);
const second = new Function("input", checker)(input);
if (first !== second || first !== expected) throw new Error("Whole independent report mismatch");
const r=JSON.parse(first);
process.stdout.write(JSON.stringify({ status: r.status, checks: r.checks, findings: r.findings, report: pin(first), native: 0 }, null, 2) + "\n");
