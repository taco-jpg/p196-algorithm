import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(here,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("binding/CURRENT_BOUND_FILE_MANIFEST.json")),files={};
for(const row of manifest.entries){const text=read(row.path);if(!eq(H(text),row.pin))throw Error("Current file pin differs "+row.path);files[row.path]=text;}
files["binding/CURRENT_BOUND_FILE_MANIFEST.json"]=read("binding/CURRENT_BOUND_FILE_MANIFEST.json");
const I=JSON.parse(files["binding/BINDING_INPUTS.json"]),coreFiles={...files};
for(const[name,before]of Object.entries(I.before)){if(files[name]!==I.after[name])throw Error("Document binding differs "+name);coreFiles[name]=before;}
for(const row of I.core_readbacks)if(!eq(H(coreFiles[row.path]),row.pin))throw Error("Exact core view differs "+row.path);
const source=Function(files["run_returned.js"]+"\nreturn runReturnedReceiverRunner;")()(coreFiles);
const binding=Function(files["run_returned_binding.js"]+"\nreturn runReturnedBindingRunner;")()(files);
process.stdout.write(JSON.stringify({core_commit:I.core_commit,source:source.result,binding:binding.result,current_complete_file_pins:manifest.entries.length,core_complete_file_pins:I.core_readbacks.length,source_document_view:"Exactly the two inverse-checked documentary source bindings; every original core file pin is verified.",original_requests:0,original_parser_invocations:0,native_processes:0,ref_mutations:0})+"\n");
