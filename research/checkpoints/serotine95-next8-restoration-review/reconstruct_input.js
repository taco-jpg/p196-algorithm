async function reconstructInput(refs,readText,H){
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
async function raw(r){const text=await readText(r);if(JSON.stringify(H(text))!==JSON.stringify(pin(r)))throw Error("Input identity mismatch "+r.path);return text;}
async function parsed(r){return JSON.parse(await raw(r));}
const input={unions:{},unionTexts:{},plan6:await parsed(refs.plan6),plan3:await parsed(refs.plan3),prospective:await parsed(refs.prospective),parserOldObjects:await parsed(refs.parserOldObjects),cases:[],descriptors:[],programs:[]};
for(const n of [104,110,111,114]){input.unionTexts[n]=await raw(refs.unions[n]);input.unions[n]=JSON.parse(input.unionTexts[n]);}
for(const r of refs.cases)input.cases.push(await parsed(r));
for(const r of refs.descriptors)input.descriptors.push(await parsed(r));
for(const r of refs.programs)input.programs.push({name:r.name,content:await raw(r),actual_git_blob:r.git_blob});
return input;
}
