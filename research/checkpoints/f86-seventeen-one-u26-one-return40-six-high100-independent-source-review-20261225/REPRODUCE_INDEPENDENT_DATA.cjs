"use strict";
const fs=require("fs"),path=require("path"),root=__dirname;
const recipe=JSON.parse(fs.readFileSync(path.join(root,"INDEPENDENT_DATA_INPUT_RECIPE.json"),"utf8"));
const H=new Function(fs.readFileSync(path.join(root,recipe.helpers),"utf8"))();
const files={};for(const row of recipe.ordered_text_inputs){const body=fs.readFileSync(path.join(root,row.file),"utf8");if(H.canon(H.fingerprint(body))!==H.canon({bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}))throw Error("Input identity differs: "+row.key);files[row.key]=body;}
const check=new Function(fs.readFileSync(path.join(root,recipe.checker),"utf8")+";return checkActual50Source;")();
const report=JSON.stringify(check(files,H),null,2)+"\n";if(report!==fs.readFileSync(path.join(root,recipe.expected_report),"utf8"))throw Error("Report differs");process.stdout.write(report);
