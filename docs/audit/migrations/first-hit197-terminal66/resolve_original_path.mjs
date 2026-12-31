import fs from "node:fs";
const m=JSON.parse(fs.readFileSync(new URL("./ORIGINAL_PATHS.json",import.meta.url),"utf8"));
const [path,selector]=process.argv.slice(2);
if(!path){process.stderr.write("Usage: node resolve_original_path.mjs ORIGINAL_PATH [GIT_BLOB_OR_SNAPSHOT]\n");process.exitCode=2;}else{
 const ix=Object.fromEntries(m.columns.map((k,n)=>[k,n]));
 const rows=m.rows.filter(r=>r[ix.original_path]===path&&(!selector||r[ix.git_blob]===selector||r[ix.occurrences].some(o=>(o[0]==="after"?m.original_after.commit:m.original_before.commit)===selector)));
 const found=rows.map(r=>({original_path:r[ix.original_path],git_blob:r[ix.git_blob],bytes:r[ix.bytes],mode:m.mode,canonical_path:r[ix.canonical_path],logical_subject_path:r[ix.logical_subject_path],preservation:r[ix.preservation],status_policy:r[ix.status_policy],occurrences:r[ix.occurrences].map(o=>({version:o[0],snapshot:o[0]==="after"?m.original_after.commit:m.original_before.commit,kind:o[1]}))}));
 process.stdout.write(JSON.stringify({matches:found.length,versions:found},null,2)+"\n");if(!found.length)process.exitCode=1;
}
