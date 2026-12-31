// Read-only metadata reproducer. Run with Node.js after fetching every exact input.
const fs=require("fs"),path=require("path"),vm=require("vm");
const root=process.argv[2]||".";
const hashSource=fs.readFileSync(path.join(root,"hash_helper.js"),"utf8");
const H=new Function(hashSource)();
const manifest=JSON.parse(fs.readFileSync(path.join(root,"input_manifest.json"),"utf8"));
const raw={};
for(const p of manifest.files){
 const body=fs.readFileSync(path.join(root,p.relative_path),"utf8");
 const pin=H.pin(body);
 if(pin.bytes!==p.bytes||pin.sha256!==p.sha256||pin.git_blob!==p.git_blob)throw new Error("Input identity differs: "+p.key);
 raw[p.key]=body;
}
const verify=require(path.resolve(root,"verify_handoff.js"));
const result=verify(raw,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
