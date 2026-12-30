import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.dirname(fileURLToPath(import.meta.url));
const manifest = JSON.parse(fs.readFileSync(path.join(root, "REPRODUCTION.json"), "utf8"));
const pins = new Map();
for (const entry of manifest.files) {
  const raw = fs.readFileSync(path.join(root, entry.path));
  const sha256 = crypto.createHash("sha256").update(raw).digest("hex");
  const git_blob = crypto.createHash("sha1").update(Buffer.from("blob " + raw.length + "\0")).update(raw).digest("hex");
  if (raw.length !== entry.bytes || sha256 !== entry.sha256 || git_blob !== entry.git_blob)
    throw new Error("Artifact pin mismatch: " + entry.path);
  pins.set(entry.path, raw);
}
const checker = pins.get("CHECKER.js").toString("utf8");
const input = pins.get("INPUT.json").toString("utf8");
const expected = pins.get("REPORT.json").toString("utf8");
const first = new Function("input", checker)(input);
const second = new Function("input", checker)(input);
if (typeof first !== "string" || first !== second || first !== expected)
  throw new Error("Whole independent review outputs differ");
const report = JSON.parse(first);
if (report.status !== "PASS_SOURCE_ONLY_UNCOMPILED" || report.checks !== 289 || report.findings !== 20)
  throw new Error("Unexpected independent review verdict");
process.stdout.write(first);
