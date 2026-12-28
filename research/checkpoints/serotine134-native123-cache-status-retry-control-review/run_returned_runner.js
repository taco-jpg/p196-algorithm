function runReturnedReview(files,bodies,inputs) {
 const reads=[],gitReads=[],stdout=[];
 const refs=new Map(Object.entries(inputs.reference_records).map(([n,r])=>[r.commit+":"+r.path,{name:n,body:bodies[n]}]));
 const fs=(path,encoding)=>{if(encoding!=="utf8")throw Error("encoding");const name=String(path).replace(/^\.\//,"");if(!(name in files))throw Error("unknown own file "+name);reads.push(name);return files[name];};
 const ex=(cmd,args,options)=>{if(cmd!=="git"||args.length!==2||args[0]!=="show"||options.encoding!=="utf8")throw Error("only pinned read-only git show supported");const r=refs.get(args[1]);if(!r)throw Error("unknown reference");gitReads.push(r.name);return r.body;};
 const m=files["reproduce.mjs"].replace('import { readFileSync } from "node:fs";\n',"").replace('import { execFileSync } from "node:child_process";\n',"");
 if(/\bimport\s/.test(m))throw Error("unexpected import");
 Function("readFileSync","execFileSync","process","console",m)(fs,ex,{argv:["node","reproduce.mjs","."]},{log:s=>stdout.push(String(s))});
 return{exit_code:0,method:"Complete returned MJS through read-only in-memory Node import adapter; no local Node or subprocess",whole_runner_executed:true,own_reads:reads,reference_reads:gitReads,stdout,report:JSON.parse(stdout.at(-1))};
}
