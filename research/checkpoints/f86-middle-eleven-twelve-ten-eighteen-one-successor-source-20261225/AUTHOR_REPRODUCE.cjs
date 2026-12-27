const fs=require("fs"),path=require("path");
const base=process.argv[2]||__dirname;
const recipe=JSON.parse(fs.readFileSync(path.join(base,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8"));
const files={};for(const x of recipe.inputs)files[x.path]=fs.readFileSync(path.join(base,x.path),"utf8");files["AUTHOR_DATA_INPUT_RECIPE.json"]=fs.readFileSync(path.join(base,"AUTHOR_DATA_INPUT_RECIPE.json"),"utf8");
const H=new Function(files["AUTHOR_HASH_HELPERS.js"]+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes,sha256bytes};")();
const verify=new Function(files["AUTHOR_DATA_CHECKER.js"]+";return verifyMirrorEighteenOneSuccessorPacket;")();
const result=verify(files,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
