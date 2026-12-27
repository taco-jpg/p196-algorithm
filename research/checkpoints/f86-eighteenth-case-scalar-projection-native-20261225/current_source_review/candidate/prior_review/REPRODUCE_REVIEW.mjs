import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const candidate=process.argv[2],output=process.argv[3],review=path.dirname(fileURLToPath(import.meta.url));
if(!candidate||!output)throw new Error("Usage: node REPRODUCE_REVIEW.mjs CANDIDATE_DIRECTORY OUTPUT_DIRECTORY");
const read=p=>fs.readFileSync(p,"utf8"),recipe=JSON.parse(read(path.join(review,"REVIEW_INPUT_RECIPE.json")));
const files={};for(const r of recipe.candidate_files)files[r.path]=read(path.join(candidate,r.path));
const supplemental={};for(const r of recipe.supplemental_files)supplemental[r.path]=read(path.join(review,r.path));
const H=new Function(read(path.join(review,"DATA_HASH_HELPERS.js"))+"\nreturn {utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon};")();
for(const r of [...recipe.candidate_files,...recipe.supplemental_files]){
 const body=Object.hasOwn(files,r.path)?files[r.path]:supplemental[r.path],p=H.fingerprint(body);
 for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r[k])throw new Error("Input binding mismatch: "+r.path+" "+k);
}
const context=JSON.parse(read(path.join(review,"ACTUAL_DATA_CONTEXT.json")));
const verify=new Function(read(path.join(review,"INDEPENDENT_DATA_CHECKER.js"))+"\nreturn verifyCaseCurrentSource;")();
const result=verify(files,supplemental,context,H),text=JSON.stringify(result,null,2)+"\n";
const author=new Function(files["AUTHOR_DATA_CHECKER.js"]+"\nreturn verifyCaseSupplierRepair;")()(files,H);
const main=JSON.parse(read(path.join(review,"INDEPENDENT_SOURCE_REVIEW.json")));
const schemaFn=new Function(read(path.join(review,"CHECK_SOURCE_REVIEW_SCHEMA.js"))+"\nreturn verifyCaseReviewSchema;")();
const schema=schemaFn(main,files,result,author,H);
fs.mkdirSync(output,{recursive:true});
fs.writeFileSync(path.join(output,"INDEPENDENT_DATA_CHECKS.json"),text);
fs.writeFileSync(path.join(output,"REPRODUCED_AUTHOR_DATA_CHECKS.json"),JSON.stringify(author,null,2)+"\n");
fs.writeFileSync(path.join(output,"SOURCE_REVIEW_SCHEMA_CHECKS.json"),JSON.stringify(schema,null,2)+"\n");
if(text!==read(path.join(review,"INDEPENDENT_DATA_CHECKS.json")))throw new Error("Independent report differs");
if(JSON.stringify(author,null,2)+"\n"!==read(path.join(review,"REPRODUCED_AUTHOR_DATA_CHECKS.json")))throw new Error("Author report differs");
if(JSON.stringify(schema,null,2)+"\n"!==read(path.join(review,"SOURCE_REVIEW_SCHEMA_CHECKS.json")))throw new Error("Schema report differs");
if(result.failed_count||schema.failed.length)throw new Error("Review DATA checks failed");
process.stdout.write(JSON.stringify({independent:result.check_count,author:author.check_count,schema:schema.check_count,status:"PASS_COMPLETE_DATA_REPRODUCTION"})+"\n");
