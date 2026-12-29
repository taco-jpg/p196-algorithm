async function saveComponentInput(n,priorCoreKey,input,tools,store,load,H,J,U,put){
const k="N"+n,fields=[],eq=(a,b)=>J(a)===J(b);
for(const [name,value] of [["run",input.run],["job",input.job],["artifact",input.artifact]])await put(k+":inputComponent:"+name,value,false,tools,store,load,H,J,U);
function bind(field,key,decode,content){const id=load(key+"Blob");if(!id||!load(key+"Readback")||!eq(H.id(content),id))throw Error("Component identity "+field);const value=decode==="json"?JSON.parse(content):content;if(!eq(value,input[field]))throw Error("Component value "+field);fields.push({field,decode,...id});}
bind("plan",k+":control:PLAN.json","json",input.files["PLAN.json"]);
bind("result",k+":projectionOriginalText","json",input.projection);
bind("log",k+":decodedOriginal","utf8",input.log);
bind("raw",k+":rawOriginalCompact","json",input.raw_text);
bind("raw_text",k+":rawOriginalCompact","utf8",input.raw_text);
bind("projection",k+":projectionOriginalText","utf8",input.projection);
for(const name of ["run","job","artifact"])bind(name,k+":inputComponent:"+name,"json",load(k+":inputComponent:"+name+"Text"));
bind("core",priorCoreKey,"json",input.files[input.plan.core_file]);
bind("pairs",k+":control:PAIRS.json","json",input.files["PAIRS.json"]);
bind("donors",k+":control:DONORS.json","json",input.files["DONORS.json"]);
bind("workflow",k+":workflow","utf8",input.workflow);
const expected=new Map(load(k+":manifest").files.map(f=>[f.path,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}]));expected.set("MANIFEST.json",load(k+":control:MANIFEST.jsonBlob"));
const files=Object.entries(input.files).map(([path,t])=>{const id=H.id(t);if(!expected.has(path)||!eq(id,expected.get(path)))throw Error("File component "+path);return{path,decode:"utf8",...id};});if(files.length!==expected.size)throw Error("File component coverage");
const receipts=Object.entries(input.builder_receipt_texts).map(([module,t])=>{const key=k+":receipt:"+module,id=load(key+"Blob");if(!id||!load(key+"Readback")||!eq(H.id(t),id))throw Error("Receipt component "+module);return{module,decode:"utf8",...id};});
const names=[...fields.map(f=>f.field),"files","builder_receipt_texts"].sort();if(!eq(names,Object.keys(input).sort())||new Set(names).size!==names.length)throw Error("Input field coverage");
const manifest={schema:"p196-native"+n+"-lossless-component-input/v1",status:"EXACT_COMPLETE_INPUT_COMPONENTS",program:load(k+":intakeProgramBlob"),fields,files,builder_receipt_texts:receipts,assembly:"Fetch each exact Git blob and verify bytes/SHA256/Git identity. Decode json fields with JSON.parse; preserve utf8 strings literally. Assemble files by path and builder_receipt_texts by module. The listed 15 fields are the complete unchanged intake input.",assembled_input_blob_created:false,proof_program_unchanged:true,source_control_and_receipt_bytes_unchanged:true};
await put(k+":intakeInputComponents",manifest,false,tools,store,load,H,J,U);return{format:"lossless-component-manifest",manifest:load(k+":intakeInputComponentsBlob")};
}