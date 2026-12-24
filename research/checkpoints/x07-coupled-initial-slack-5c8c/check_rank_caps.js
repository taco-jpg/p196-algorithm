#!/usr/bin/env node
// Inspect only two 19-entry projections of already published rank data.
const fs = require("node:fs");
const crypto = require("node:crypto");
const source = fs.readFileSync(process.argv[2] ||
  "lean/P196/X07AdaptiveZeros/CoupledRankData.lean", "utf8");
const digest = crypto.createHash("sha256").update(source).digest("hex");
if (digest !== "b1343a33e01412869635c65126a5c3aa1bbd04d220a7bea0ac7bbf8aacae178c")
  throw new Error("Source hash mismatch");
function defBody(name) {
  const expression = new RegExp("(?:private )?def " + name +
    "\\b[\\s\\S]*?:=\\s*([\\s\\S]*?)(?=\\n(?:private )?(?:def|theorem) |$)");
  const match = source.match(expression);
  if (!match) throw new Error("Missing " + name);
  return match[1].trim();
}
function selector(name) {
  const tokens = defBody(name).match(/if|then|else|i|<|\d+/g);
  let position = 0;
  const take = () => tokens[position++];
  function parse() {
    const token = take();
    if (token !== "if") return BigInt(token);
    if (take() !== "i" || take() !== "<") throw new Error("if");
    const bound = BigInt(take());
    if (take() !== "then") throw new Error("then");
    const yes = parse();
    if (take() !== "else") throw new Error("else");
    return [bound, yes, parse()];
  }
  const tree = parse();
  if (position !== tokens.length) throw new Error("Unparsed data");
  return index => {
    let branch = tree;
    while (Array.isArray(branch)) branch = index < branch[0] ? branch[1] : branch[2];
    return branch;
  };
}
function unpack(name) {
  const block = selector(name + "Block");
  const base = BigInt(defBody(name).match(/\/\s*(\d+)\^\(i%16\)/)[1]);
  return index => block(index / 16n) / (base ** (index % 16n)) % base;
}
const outer = BigInt(defBody("globalOuterCode"));
const slice = unpack("globalSliceCode");
const matrix = unpack("globalMatrixCode");
const row = unpack("globalRowCode");
const rows = [];
for (const [p, f] of [[6, 14], [2, 9]]) {
  const si = outer / (32n ** 7n) % 32n;
  const mi = slice(si) / (512n ** BigInt(p)) % 512n;
  const ri = matrix(mi) / (4096n ** BigInt(f)) % 4096n;
  const packed = row(ri);
  const entries = [];
  for (let t = 0; t < 19; t++) {
    const code = packed / (262144n ** BigInt(t)) % 262144n;
    const rankBase = Number(code % 128n), rankIndex = Number(code / 128n);
    const rankCap = rankIndex === 0 ? 0 : rankIndex <= 18 ? 19 : 51;
    entries.push({t, rankBase, rankIndex, rankCap, bound: rankBase + rankCap});
  }
  rows.push({a: 8, p, f, si: Number(si), mi: Number(mi), ri: Number(ri),
    packed_row: packed.toString(), entries, maxBound: Math.max(...entries.map(e => e.bound))});
}
process.stdout.write(JSON.stringify({source_sha256: digest, finite_evaluations: 38,
  rows, status: "exact existing-data projection; not yet Lean verified"}, null, 2) + "\n");
