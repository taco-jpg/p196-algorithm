import fs from "node:fs";
import {createHash} from "node:crypto";

const input = fs.readFileSync(process.argv[2]);
const expected = "475eb825a40b0dcd046622b9ac20c4c993027332a389b8dd84ca399ae38bb192";
const actual = createHash("sha256").update(input).digest("hex");
if (actual !== expected) throw new Error("retained temporal export digest mismatch");
const temporal = JSON.parse(input.toString("utf8"));
const key = value => JSON.stringify(value);
const results = [];
for (const b of [0,80,160]) {
  const domains = {53: [[12,10],[12,14]]}, edges = {};
  for (let s=52; s>=45; s--) {
    const table = temporal.tables.find(t => t.time === b+s);
    if (!table) throw new Error("missing original independent-offset table");
    const allowed = new Set(domains[s+1].map(key));
    const surviving = table.tuples.filter(q =>
      allowed.has(key(q.slice(table.source_length+1))));
    const seen = new Set(), source = [];
    for (const q of surviving) {
      const prefix = q.slice(0,table.source_length), id = key(prefix);
      if (!seen.has(id)) {seen.add(id); source.push(prefix);}
    }
    source.sort((a,b) => {
      for (let i=0;i<a.length;i++) if (a[i]!==b[i]) return a[i]-b[i];
      return 0;
    });
    domains[s] = source;
    edges[s] = surviving;
  }
  results.push({offset:b,domains,
    edge_counts:Object.fromEntries(Object.entries(edges).map(([s,e]) => [s,e.length])),
    domains_counts:Object.fromEntries(Object.entries(domains).map(([s,e]) => [s,e.length]))});
}
const result = {schema:1,
  status:"COMPUTATIONAL_ONLY_WITH_EXPLICIT_PHASE53_PREMISE",
  input_sha256:expected,terminal:[[12,10],[12,14]],
  independent_offset_results:results,
  domains_equal_by_exact_comparison:results.every(r => key(r.domains)===key(results[0].domains))};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
