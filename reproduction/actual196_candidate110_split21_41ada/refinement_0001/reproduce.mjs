import fs from "node:fs";
const read = p => fs.readFileSync(new URL(p, import.meta.url), "utf8");
const loadFunction = p => (0, eval)("(" + read(p) + ")");
const data = loadFunction("computation/extract_literal_inputs.js")(
  read("inputs/Candidate110Closure.lean"),
  read("inputs/Agent107TransducerTablesData.lean"),
  read("inputs/TwentyStateData.lean"),
  JSON.parse(read("inputs/TwentyOneStateCertificate.json"))
);
const initial = loadFunction("computation/analyze_initial_split.js")(data);
const member = loadFunction("computation/analyze_routing_member.js");
const summary = [];
for (let mask = 0; mask < 128; mask++) {
  const result = mask === 8 ? initial : member(data, mask);
  summary.push({mask, contradiction: result.contradiction, bounds: result.bounds});
}
process.stdout.write(JSON.stringify({initial, members: summary}, null, 2) + "\n");
