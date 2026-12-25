// Reproduce only the finite width controls for the frozen nineteen-word list.
// No inverse search or orbit generation. Usage: node check_width_completions.mjs
import fs from "node:fs";
const words = JSON.parse(fs.readFileSync(new URL("./residuals.json", import.meta.url), "utf8"));
function coefficientValue(p, W) {
  let value = 0n, power = 1n;
  for (let i = 0; i < W; ++i) {
    const q = i < 6 ? p[i] : p[W - 1 - i];
    value += BigInt(q) * power;
    power *= 10n;
  }
  return value;
}
const controls = words.map(word => ({
  word,
  width10_reflection: word[4] === word[5],
  width10_value_mod3: word[4] === word[5] ? Number(coefficientValue(word, 10) % 3n) : null,
  width11_center_even: word[5] % 2 === 0,
  width11_value_mod11: word[5] % 2 === 0 ? Number(coefficientValue(word, 11) % 11n) : null
}));
if (controls.some(r => r.width10_reflection && r.width10_value_mod3 !== 0)) throw Error("Width10 implication failed");
if (controls.some(r => r.width11_center_even && r.width11_value_mod11 === 0)) throw Error("Width11 implication failed");
process.stdout.write(JSON.stringify(controls, null, 2) + "\n");
