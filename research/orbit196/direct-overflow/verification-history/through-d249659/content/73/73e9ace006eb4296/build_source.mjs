import fs from "node:fs";
const p=JSON.parse(fs.readFileSync(new URL("construction_parts.json",import.meta.url),"utf8"));
const source=p.header+p.actual+"\n\n"+p.below+"\n\n"+p.modes+p.profiles.join("")+p.publics+p.footer;
process.stdout.write(source);
