import fs from "node:fs";
import path from "node:path";
const root = path.resolve(process.argv[2] || path.dirname(new URL(import.meta.url).pathname));
const index = JSON.parse(fs.readFileSync(path.join(root,"inputs.json"),"utf8"));
const I = {};
for (const row of index.inputs) {
  I[row.key] = {
    body: fs.readFileSync(path.join(root,row.relative_path),"utf8"),
    pin: {bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},
    relative_path: row.relative_path
  };
}
const integrity=fs.readFileSync(path.join(root,"integrity.js"),"utf8");
const checker=fs.readFileSync(path.join(root,"review.js"),"utf8");
const result=new Function("I",integrity+"\n"+checker+"\nreturn reviewWidthEleven(I);")(I);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.counts.failed ? 1 : 0;
