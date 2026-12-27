function checkMiddlePacket(input) {
  const {H, map, parent, core655, repair, report144} = input;
  const f=map.files, s=f["RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenEleven.lean"];
  const bank=JSON.parse(parent.files["full_project_sources.json"]), checks=[];
  const ck=(name,pass)=>{checks.push({name,pass:!!pass});};
  const norm=x=>x.replace(/\s+/g,"").trim();
  const body=x=>typeof x==="string"?x:x.text;
  const contractRows=JSON.parse(f["project_contracts.json"]);
  const resolve=loc=>{
    if(loc.startsWith("inherited/middle_complete_author_map.json#/files/full_project_sources.json#/"))return bank[loc.split("#/").at(-1)].text;
    if(loc.startsWith("inherited/middle_complete_author_map.json#/files/"))return parent.files[loc.slice("inherited/middle_complete_author_map.json#/files/".length)];
    return f[loc];
  };
  const ident=(label,text,id)=>{
    ck(label+" bytes",typeof text==="string"&&H.bytesOf(text).length===id.bytes);
    ck(label+" sha256",typeof text==="string"&&H.sha256(text)===id.sha256);
    const g=id.git_blob||id.git_blob_computed||id.actual_or_computed_git_blob||id.actual_git;
    if(g)ck(label+" Git object",typeof text==="string"&&H.gitBlob(text)===g);
  };
  ident("subject",s,JSON.parse(f["source_identity.json"]));
  const binding=JSON.parse(f["BYTE_BINDING.json"]);
  for(const x of binding.files)ident("author member "+x.path,f[x.path],x);
  ck("exact author file cardinality",Object.keys(f).length===36&&binding.files.length===35);
  const bindings=JSON.parse(f["supplier_bindings.json"]);
  for(const x of bindings){
    const text=resolve(x.full_source_locator);ident("full supplier "+x.module,text,x.identity);
    if(x.accepted654_exact){const p=core655.pairs[x.accepted_ordinal-1];ck("accepted prefix tuple "+x.module,JSON.stringify(p)===JSON.stringify(x.accepted_tuple)&&p.source_sha256===H.sha256(text));}
  }
  for(const x of contractRows){
    const text=resolve(x.source_locator);ident("project contract "+x.name,x.complete_contract,x.contract_identity);
    ck("complete project API at exact offset "+x.name,text.slice(x.source_offset,x.source_offset+x.complete_contract.length)===x.complete_contract);
    ck("unique project API "+x.name,text.split(x.complete_contract).length===2);
    if(x.module.endsWith("SevenEvenOpening"))ck("repaired canonical API "+x.name,repair.includes(x.complete_contract));
  }
  for(const x of JSON.parse(f["standard_contracts.json"])){
    const text=resolve(x.full_source_locator);ident("Standard full "+x.qualified_name,text,x.full_source_identity);ident("Standard contract "+x.qualified_name,x.complete_text,x.identity);
    ck("complete Standard declaration in source "+x.qualified_name,text.includes(x.complete_text));
  }
  const prelude=parent.files["standard/Init/Prelude.lean"], initCore=parent.files["standard/Init/Core.lean"];
  for(const x of JSON.parse(f["constructor_bindings.json"])){ident("constructor "+x.name,x.text,x.identity);ck("constructor complete defining source "+x.name,[prelude,initCore].some(z=>typeof z==="string"&&z.includes(x.text)));}
  for(const x of JSON.parse(f["pure_aliases.json"])){
    const current=f[x.current_full_source_locator], historical=bank[x.defining_module].text;
    ck("exact inherited alias "+x.name,historical.includes(x.complete_macro)&&repair.includes(x.complete_macro));
    ck("literal complete current private target "+x.name,current.includes(x.current_complete_target_body)&&x.current_complete_target_body===x.complete_target_body);
    ck("private route same module/name "+x.name,x.complete_macro.includes("`"+x.target_module)&&x.complete_macro.includes("`"+x.target_qualified_name));
  }
  const newDecls=JSON.parse(f["complete_new_declarations.json"]);
  for(const x of newDecls){ident("new declaration "+x.name,x.complete_text,x);ck("complete new declaration in subject "+x.name,s.includes(x.complete_text));ck("complete current header "+x.name,x.complete_text.startsWith(x.header));}
  ck("ten theorem bodies",newDecls.filter(x=>x.kind==="theorem").length===10);
  ck("one new predicate",newDecls.filter(x=>x.kind==="abbrev").length===1);
  ck("no unchecked proof commands",!/(\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s|^\s*constant\s)/m.test(s));
  ck("one exact import",/^import P196\.UniformCapLeftTailDynamics\.RootEightPhaseFortyThreeSevenEightElevenOneMiddleActual\n/.test(s)&&(s.match(/^import /gm)||[]).length===1);
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("unchanged option "+option,s.includes("set_option "+option));
  const auditNames=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ck("six unique exact public audits",auditNames.length===6&&new Set(auditNames).size===6&&auditNames.every(x=>newDecls.some(d=>d.kind==="theorem"&&!d.private&&x==="UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven."+d.name)));
  const strip=x=>{x=x.trim();while(x[0]==="("){let depth=0,last=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")depth++;if(x[i]===")")depth--;if(depth===0){last=i;break;}}if(last!==x.length-1)break;x=x.slice(1,-1).trim();}return x;};
  const and=x=>{x=strip(x);let depth=0;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))depth++;if(")]}".includes(x[i]))depth--;if(x[i]==="∧"&&depth===0)return[x.slice(0,i).trim(),x.slice(i+1).trim()];}return null;};
  const result=h=>{let depth=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))depth++;if(")]}".includes(h[i]))depth--;if(h[i]===":"&&depth===0)return h.slice(i+1).trim();}throw Error("header result missing");};
  for(const x of JSON.parse(f["physical_parent_preservation.json"])){
    const d=newDecls.find(d=>d.name===x.newName),p=contractRows.find(c=>c.name===x.oldName);
    const oldResult=result(p.complete_contract),newResult=result(d.header),parts=and(newResult);
    ck("whole physical parent literal "+x.newName,!!parts&&norm(strip(parts[0]))===norm(strip(oldResult)));
    const oldArgs=p.complete_contract.slice(p.complete_contract.indexOf(x.oldName)+x.oldName.length,p.complete_contract.length-oldResult.length-1).trim();
    const newArgs=d.header.slice(d.header.indexOf(x.newName)+x.newName.length,d.header.length-newResult.length-1).trim();
    ck("whole physical caller binders literal "+x.newName,norm(oldArgs)===norm(newArgs));
    ck("only appended current conditional "+x.newName,parts[1].includes("MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →")&&parts[1].includes("ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q"));
  }
  const projectByName=Object.fromEntries(contractRows.map(x=>[x.name,x.complete_contract]));
  const definitionResult=name=>projectByName[name].slice(projectByName[name].indexOf(":=")+2).trim();
  const project=(type,parts)=>{let t=type;for(const p of parts){const pair=and(t);if(!pair)throw Error("projection of non-conjunction");t=pair[Number(p)-1];}return strip(t);};
  for(const x of JSON.parse(f["typed_projections.json"])){
    const parts=x.expression.split(".").slice(1),actual=project(definitionResult(x.base),parts);
    ck("typed physical projection "+x.expression,norm(actual)===norm(x.type));
  }
  const fields=x=>{const out=[];let t=x;while(true){const q=and(t);if(!q){out.push(strip(t));break;}out.push(strip(q[0]));t=q[1];}return out;};
  const existsBody=text=>{text=text.slice(text.indexOf(":=")+2).trim();if(!text.startsWith("∃"))return text;let depth=0;for(let i=0;i<text.length;i++){if("([{".includes(text[i]))depth++;if(")]}".includes(text[i]))depth--;if(text[i]===","&&depth===0)return text.slice(i+1).trim();}throw Error("exists fields missing");};
  for(const [name,x] of Object.entries(JSON.parse(f["actual_word_layouts.json"]))){
    ck("whole consumed record definition "+name,projectByName[name]===x.complete_contract);
    const fs=fields(existsBody(x.complete_contract));ck("complete record field count "+name,fs.length===x.fields.length);
    for(const [i,z] of x.field_mapping.entries())ck("record field "+name+" "+z.name,z.one_based_index===i+1&&norm(fs[i])===norm(z.source_field));
    const obtain=new RegExp("obtain ⟨"+x.witnesses.join("\\s*,\\s*")+"\\s*,\\s*"+x.fields.join("\\s*,\\s*")+"⟩").test(s);
    ck("complete obtain field order "+name,obtain);
  }
  const newRecord=JSON.parse(f["new_record_layout.json"]),nr=newDecls.find(d=>d.name==="MiddleTenElevenTrace");
  ck("whole new record literal",nr.complete_text===newRecord.full_definition);
  const newFields=fields(existsBody(nr.complete_text));ck("all30 new fields",newFields.length===30&&newFields.every((x,i)=>norm(x)===norm(newRecord.fields[i])));
  const oldCore=JSON.parse(f["authority/core654.json"]);ck("all654 exact preceding accepted tuples retained",JSON.stringify(oldCore.pairs)===JSON.stringify(core655.pairs.slice(0,654)));
  const opening=core655.pairs[654];ck("new655 source matches current four private routes",opening.source_sha256===H.sha256(f["support/RootEightPhaseFortyThreeSevenSevenOpeningRows.lean"]));
  ck("current EvenOpening repair peer exact",report144.subject.sha256===H.sha256(repair)&&report144.preservation.public_statement_unchanged===true);
  return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),scope:"Independent exact source/API/type/record checks. No Lean or supplier proof execution."};
}