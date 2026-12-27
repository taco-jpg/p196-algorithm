function runReturnedRunner(files) {
  const reads=[],outputs=[];
  class ReadOnlyURL {
    constructor(part,base){
      const prior=base instanceof ReadOnlyURL?base.path:String(base||"");
      const joined=part.startsWith("/")?part:prior.slice(0,prior.lastIndexOf("/")+1)+part;
      const stack=[];for(const s of joined.split("/")){if(!s||s===".")continue;if(s===".."){if(!stack.length)throw Error("path escape");stack.pop();}else stack.push(s);}
      this.path="/"+stack.join("/")+(joined.endsWith("/")?"/":"");
    }
  }
  const readFileSync=(url,encoding)=>{if(!(url instanceof ReadOnlyURL)||encoding!=="utf8")throw Error("read-only UTF8 adapter");const p=url.path.slice(1);if(!(p in files))throw Error("missing "+p);reads.push(p);return files[p];};
  let source=files["runtime_assembly/reproduce_binding.mjs"];
  const importLine='import {readFileSync} from "node:fs";\n';
  if(!source.startsWith(importLine))throw Error("exact runner import");
  source=source.slice(importLine.length).replace("import.meta.url",JSON.stringify("/runtime_assembly/reproduce_binding.mjs"));
  if(/\bimport\b/.test(source))throw Error("unsupported import");
  Function("readFileSync","URL","console",source)(readFileSync,ReadOnlyURL,{log:x=>outputs.push(String(x))});
  return {outputs,read_count:reads.length,read_paths:reads,qualification:"Whole published MJS executed through an explicit read-only UTF8 Node-import adapter in JavaScript. No Node, Python, Lean, native or original endpoint invocation."};
}
