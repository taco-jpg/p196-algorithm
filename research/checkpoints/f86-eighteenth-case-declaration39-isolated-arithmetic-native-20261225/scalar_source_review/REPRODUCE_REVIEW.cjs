"use strict";
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]||"."),output=process.argv[3];
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),json=p=>JSON.parse(read(p));
const recipe=json("REVIEW_INPUT_RECIPE.json");
const H=new Function(read(recipe.hash_helper)+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};")();
const files={};
for(const row of recipe.source_inputs){const body=read(row.stored_file),p=H.fingerprint(body);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==row[k])throw Error("Input mismatch "+row.file+" "+k);files[row.file]=body;}
const authorRecipe=JSON.parse(files["DATA_INPUT_RECIPE.json"]),authorFiles={};
for(const row of authorRecipe.inputs)authorFiles[row.file]=files[row.file];
const author=new Function(files[authorRecipe.checker]+";return "+authorRecipe.entrypoint+";")();
const authorText=JSON.stringify(author(authorFiles,H),null,2)+"\n";
if(authorText!==read(recipe.expected_author_report)||authorText!==files[authorRecipe.saved_report])throw Error("Author report differs");
const rb={};for(const row of recipe.author_readback_inputs){const body=read(row.stored_file);if(H.fingerprint(body).git_blob_sha1!==row.git_blob_sha1)throw Error("Readback mismatch "+row.file);rb[row.file]=body;}
const verify=new Function(read(recipe.independent_checker)+";return "+recipe.independent_entrypoint+";")();
const report=verify(files,json(recipe.actual_git_inputs),H,authorText,rb),serialized=JSON.stringify(report,null,2)+"\n";
if(report.failed!==0||report.check_count!==recipe.expected_independent_checks||serialized!==read(recipe.expected_report))throw Error("Independent report differs");
const main=json("INDEPENDENT_SOURCE_REVIEW.json"),types=JSON.parse(files["PUBLIC_TYPES.json"]);
const schema=new Function(read("CHECK_SOURCE_REVIEW_SCHEMA.js")+";return checkCaseScalarSourceReviewSchema;")();
const sr=schema(main,types,H.fingerprint(files[types.source.file]),H.fingerprint(files[types.audit.file]),report,H);
if(JSON.stringify(sr,null,2)+"\n"!==read(recipe.expected_schema_report))throw Error("Schema report differs");
if(output)fs.writeFileSync(output,serialized);else process.stdout.write(serialized);
