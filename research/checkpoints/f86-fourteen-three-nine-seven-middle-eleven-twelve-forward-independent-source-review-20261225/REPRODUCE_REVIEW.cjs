const fs=require("node:fs"),path=require("node:path");
const [dir,out]=process.argv.slice(2);if(!dir||!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_ROOT OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(dir,p),"utf8"),parse=p=>JSON.parse(read(p));
const recipe=parse("REVIEW_INPUT_RECIPE.json"),I=parse(recipe.input_context);
I.files=Object.fromEntries(recipe.candidate_paths.map(p=>[p,read(recipe.candidate_prefix+p)]));
for(const [key,p] of Object.entries(recipe.references))I[key]=parse(p);
I.authorReproduction=read(recipe.author_reproduction);
const H=eval(read(recipe.hash_helper)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const check=eval(read(recipe.checker)+"\nverifyIndependentElevenTwelve");
const result=check(I,H),text=JSON.stringify(result,null,2)+"\n";
fs.writeFileSync(out,text);
if(text!==read(recipe.expected_report))throw Error("Exact independent report mismatch");
if(result.failed.length)throw Error("Independent DATA failed");

