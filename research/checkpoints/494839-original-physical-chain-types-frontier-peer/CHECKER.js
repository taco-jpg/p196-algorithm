function reviewFivePhysicalDrivers(input,textPin) {
 const checks=[];
 const ck=(id,ok,detail=null)=>checks.push({id,pass:!!ok,...(ok?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ws=s=>s.replace(/\s+/g," ").trim();
 function maskComments(s){
   let out="",depth=0,line=false;
   for(let i=0;i<s.length;i++){
     if(line){if(s[i]==="\n"){line=false;out+="\n";}else out+=" ";continue;}
     if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i++;}
       else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i++;}
       else out+=s[i]==="\n"?"\n":" ";continue;}
     if(s.slice(i,i+2)==="--"){line=true;out+="  ";i++;continue;}
     if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i++;continue;}
     out+=s[i];
   }
   return out;
 }
 function sourceHeaders(raw){
   const mask=maskComments(raw),out=[];
   const re=/^(?:(private|noncomputable|protected) )?(def|abbrev|theorem|lemma|structure|inductive) ([A-Za-z0-9_']+)\b/gm;
   for(const m of mask.matchAll(re)){
     if(m[1]==="private")continue;
     let depth=0,end=-1;
     for(let i=m.index+m[0].length;i<mask.length;i++){
       if(depth===0&&(mask.slice(i,i+2)===":="||/^\n[ ]*\|/.test(mask.slice(i)))){end=i;break;}
       if("([{".includes(mask[i]))depth++; else if(")]}".includes(mask[i]))depth--;
     }
     if(end<0)throw new Error("Header separator "+m[3]);
     const header=raw.slice(m.index,end).trimEnd(),tail=header.slice(m[0].length).trim();
     let i=0;const binders=[];
     while(i<tail.length&&"([{".includes(tail[i])){
       const start=i;let dep=0;
       do{if("([{".includes(tail[i]))dep++;else if(")]}".includes(tail[i]))dep--;i++;}while(i<tail.length&&dep>0);
       binders.push(tail.slice(start,i));while(/\s/.test(tail[i]||"")&&i<tail.length)i++;
     }
     let result;
     if(tail[i]===":")result=tail.slice(i+1).trim();
     else if(m[2]==="abbrev"&&m[3]==="MarkedRun"&&tail==="")result="Type";
     else throw new Error("No explicit result "+m[3]+": "+tail.slice(i));
     out.push({start:m.index,end:m.index+header.length,kind:m[2],name:m[3],header,binders,result,
       fullType:binders.length?"∀ "+binders.join(" ")+",\n"+result:result});
   }
   return out;
 }
 function driverExamples(raw){
   const starts=[...raw.matchAll(/^example :/gm)],out=[];
   for(let j=0;j<starts.length;j++){
     const start=starts[j].index,end=j+1<starts.length?starts[j+1].index:raw.indexOf("#print axioms",start);
     const body=raw.slice(start,end).trim();
     let depth=0,sep=-1;
     for(let i="example :".length;i<body.length;i++){
       if(depth===0&&body.slice(i,i+2)===":="){sep=i;break;}
       if("([{".includes(body[i]))depth++;else if(")]}".includes(body[i]))depth--;
     }
     if(sep<0)throw new Error("No example assignment");
     const wrap=body.slice("example :".length,sep).trim();
     if(!wrap.startsWith("(")||!wrap.endsWith(")"))throw new Error("Expected whole-type wrapper");
     out.push({type:wrap.slice(1,-1),value:body.slice(sep+2).trim(),full:body});
   }
   return out;
 }
 let totalTypes=0,totalAudits=0,totalDriverBytes=0,aliases=0;
 const knownSources=["0a19622300e57b8ee24aced6de54dbefc47bf090","555818865744064ce0a58c371da53fc516fea6e8","9819d0cd02a535246a91f6e1406fe5743e0552d8","12789977b2fa25f843c24bfaaa773e7c79f9b540","b480013c9774dd254bd47d6d0a0a0ed58090aedc"];
 for(let ix=0;ix<input.packet.targets.length;ix++){
   const t=input.packet.targets[ix],s=input.sources[t.module].raw,d=input.drivers[t.module].raw,tag=t.module;
   ck(tag+":fixed_source",t.source.git_blob===knownSources[ix]);
   ck(tag+":whole_source_identity",same(textPin(s),t.source));
   ck(tag+":whole_driver_identity",same(textPin(d),t.driver));
   ck(tag+":single_import",eq([...d.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
   ck(tag+":namespace",eq([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[t.namespace])&&d.includes("\nnamespace "+t.namespace+"\n"));
   ck(tag+":opens",eq([...s.matchAll(/^open .+$/gm)].map(x=>x[0]),[...d.matchAll(/^open .+$/gm)].map(x=>x[0])));
   ck(tag+":no_hidden_lexical_parameters",!/^\s*(?:variable|universe|local notation|notation|scoped|attribute)\b/m.test(s));
   ck(tag+":scope",d.includes("set_option autoImplicit false\n")&&d.includes("set_option Elab.async false\n")&&d.includes("noncomputable section\n")&&d.endsWith("\nend "+t.namespace+"\nend\n"));
   const hs=sourceHeaders(s),es=driverExamples(d);
   ck(tag+":complete_public_order",eq(hs.map(x=>t.namespace+"."+x.name),t.types.map(x=>x.name)));
   ck(tag+":example_count",es.length===hs.length);
   for(let j=0;j<hs.length;j++){
     const h=hs[j],r=t.types[j],e=es[j],id=tag+":"+h.name;
     ck(id+":kind",r.kind===h.kind);
     ck(id+":exact_header",r.header===h.header);
     ck(id+":header_extent",r.source_header_utf16.start===h.start&&r.source_header_utf16.end===h.end);
     ck(id+":header_hash",same(textPin(h.header),r.header_identity));
     ck(id+":binders",eq(h.binders.map(ws),r.binders.map(ws)));
     ck(id+":result",ws(h.result)===ws(r.result_type));
     ck(id+":full_type",ws(h.fullType)===ws(r.full_type));
     ck(id+":actual_imported_type",ws(e.type)===ws(h.fullType));
     ck(id+":exact_imported_value",e.value==="@"+t.namespace+"."+h.name);
     const isAlias=h.name==="MarkedRun";
     ck(id+":alias_type_rule",r.alias_result_type_explicitly_inferred===isAlias&&(!isAlias||s.slice(h.end).startsWith(" := Nat × Option Nat")));
     if(isAlias)aliases++;
   }
   const sourceAudits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[0]);
   const expected=sourceAudits.map(x=>{const n=x.slice("#print axioms ".length);return n.includes(".")?n:t.namespace+"."+n;});
   ck(tag+":source_audits",eq(sourceAudits,t.source_literal_audits));
   ck(tag+":expected_audits",eq(expected,t.expected_ordered_audits));
   ck(tag+":driver_audits",eq([...d.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),expected));
   const op=input.addition.operations[ix];
   ck(tag+":addition_path",op.path===t.driver_path&&op.before===null&&op.operation==="CREATE_IF_ABSENT_EXACT_BYTES");
   ck(tag+":addition_complete_bytes",op.complete_after_utf8===d&&same(op.after,t.driver));
   ck(tag+":inverse",op.inverse.operation==="REMOVE_ONLY_IF_EXACT_BYTES"&&same(op.inverse.expected,t.driver)&&op.inverse.result===null);
   ck(tag+":unchanged_base_source",input.addition.base_sources[ix].module===t.module&&same(input.addition.base_sources[ix].source,t.source));
   totalTypes+=hs.length;totalAudits+=expected.length;totalDriverBytes+=t.driver.bytes;
 }
 ck("exact_five_subjects",input.packet.targets.length===5&&input.addition.operations.length===5);
 ck("total_types",totalTypes===69&&input.packet.counts.full_public_types===69);
 ck("total_audits",totalAudits===21&&input.packet.counts.ordered_audits===21);
 ck("total_driver_bytes",totalDriverBytes===20580&&input.packet.counts.driver_bytes===20580);
 ck("sole_inferred_alias",aliases===1);
 ck("no_source_mutation",input.addition.no_subject_source_mutation===true);
 ck("no_execution",input.addition.no_runtime_execution===true&&Object.values(input.packet.execution).every(x=>x===0));
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196.five_physical_driver_distinct_checks.v1",comparisons:checks.length,findings:findings.length,checks,open_findings:findings,
  scope:"Independent complete header, binder, expected-type, lexical-scope, audit and whole-addition joins only. Existing proof bodies are neither re-proved nor executed."};
}
