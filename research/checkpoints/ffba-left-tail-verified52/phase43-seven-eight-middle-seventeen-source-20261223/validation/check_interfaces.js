function checkO17Interfaces(I){
 const {H,bank,contracts,standard,standardContracts,suppliers,aliases,core}=I,c=[];
 const ck=(name,p)=>c.push({name,pass:!!p}),id=(t,r)=>H.bytesOf(t).length===r.bytes&&H.sha256(t)===r.sha256&&H.gitBlob(t)===(r.git_blob||r.git_blob_computed);
 for(const[m,v]of Object.entries(bank))ck("full supplier bank "+m,id(v.text,v));
 for(const r of suppliers){ck("supplier exact "+r.module,id(bank[r.module].text,r.identity));if(r.accepted_ordinal)ck("accepted tuple "+r.accepted_ordinal,JSON.stringify(core.pairs[r.accepted_ordinal-1])===JSON.stringify(r.accepted_pair)&&H.sha256(bank[r.module].text)===r.accepted_pair.source_sha256);}
 for(const r of contracts){const t=bank[r.module].text;ck("complete API "+r.module+"."+r.name,id(r.complete_contract,r.contract_identity)&&id(t,r.full_source_identity)&&t.slice(r.source_offset,r.source_offset+r.complete_contract.length)===r.complete_contract);}
 for(const[p,v]of Object.entries(standard))ck("full Standard "+p,id(v.text,v));
 for(const r of standardContracts)ck("complete Standard API "+r.qualified_name,id(r.complete_text,r.identity)&&id(standard[r.full_source_path].text,r.full_source_identity)&&standard[r.full_source_path].text.includes(r.complete_text));
 for(const r of aliases){ck("pure alias "+r.name,bank[r.defining_module].text.includes(r.complete_macro));ck("private target "+r.name,bank[r.target_module].text.includes(r.current_complete_target_body)&&id(bank[r.target_module].text,r.current_target_source));}
 return c;
}
