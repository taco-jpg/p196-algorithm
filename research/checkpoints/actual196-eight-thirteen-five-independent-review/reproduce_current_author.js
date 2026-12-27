function reproduceAuthor8135(E){
 const virtual=E.author.files,readPaths=[],stdout=[];
 class MemoryURL{constructor(relative,base){const p=String(base).slice("file:///author/".length);const combined=p.slice(0,p.lastIndexOf("/")+1)+relative;const parts=[];for(const v of combined.split("/")){if(!v||v===".")continue;if(v==="..")parts.pop();else parts.push(v);}this.path=parts.join("/");}toString(){return "file:///author/"+this.path;}}
 const readFileSync=(u,enc)=>{if(enc!=="utf8"||!(u.path in virtual))throw Error("Unapproved author read");if(u.path==="incoming_prefix.js")throw Error("Scalar program execution is not authorized");readPaths.push(u.path);return virtual[u.path];};
 const runner=virtual["reproduce.mjs"],line='import {readFileSync} from "node:fs";\n';if(!runner.startsWith(line))throw Error("Unexpected author import");
 Function("readFileSync","URL","process",runner.replace(line,"").replaceAll("import.meta.url",'"file:///author/reproduce.mjs"'))(readFileSync,MemoryURL,{stdout:{write:s=>stdout.push(s)}});
 return {schema:"p196-8135-author-returned-text-reproduction-v1",status:"PASS",whole_saved_runner:true,adapter:"Only readFileSync, URL/import.meta.url and stdout supplied from a fixed map of complete returned UTF-8 texts; saved ESM body otherwise exact.",read_paths:readPaths,stdout:stdout.join(""),scalar_census_reexecutions:0,native_invocations:0,runner_loaded_scalar_program:false,scalar_program_read_as_text_during_review:true};
}
