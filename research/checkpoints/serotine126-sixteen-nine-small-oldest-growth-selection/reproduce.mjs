import fs from "node:fs/promises";
const root = new URL(".", import.meta.url);
const read = async name => fs.readFile(new URL(name, root), "utf8");
const manifest = JSON.parse(await read("AUTHOR_INPUTS_MANIFEST.json"));
const makeHash = (0, eval)("(" + await read("hash_factory.js") + ")");
const hash = makeHash(await read("streaming_digests.js"), await read("hash_text.js"));
const parts = [];
for (const part of manifest.parts) {
 const text = await read(part.path);
 if (JSON.stringify(hash(text)) !== JSON.stringify(part.pin)) throw Error("Input part mismatch: " + part.path);
 parts.push(text);
}
const whole = parts.join("");
if (JSON.stringify(hash(whole)) !== JSON.stringify(manifest.whole)) throw Error("Whole input mismatch");
const check = (0, eval)("(" + await read("check_source.js") + ")");
const actual = check(JSON.parse(whole), hash);
const expected = JSON.parse(await read("AUTHOR_CHECKS.json"));
if (actual.checks_failed || JSON.stringify(actual) !== JSON.stringify(expected)) throw Error("Author reproduction mismatch");
console.log(JSON.stringify({status:actual.status,checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,lean_execution:false,native_acceptance:false}));
