function reviewSemanticRepairs(H,load){
 const a=load("semantic55_repair_api"),inv=load("semantic55_repair_inverse"),ev=load("semantic55_repair_evidence"),checks=[],check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>({git_blob:H.gitBlobBytes(H.utf8Bytes(t)),bytes:H.byteLength(t),sha256:H.sha256Text(t)}),same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const whole=new Map(a.whole_sources.map(w=>[w.module,w])),reg=new Map(load("registry959").map(w=>[w.module,w])),consumed=new Set(load("consumption582").consumed_source_ids),records=new Map(load("native55_source_evidence").records.map(r=>[r.path,r]));
 const headers=src=>[...src.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|structure|instance)\b[\s\S]*?(?=:=| where)/gm)].map(m=>m[0]);
 for(const w of a.whole_sources){check("wholepin:"+w.module,same(pin(w.full_source),w.source));check("imports:"+w.module,eq([...w.full_source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),w.imports));}
 let regions=0;const bodyChanges=[];
 for(const e of inv.entries){
  const s=a.subjects.find(x=>x.original55_index===e.index),w=whole.get(s.module),b=ev.subjects.find(x=>x.index===e.index);
  check("oldhash:"+e.index,same(pin(e.old_source),e.old));check("newhash:"+e.index,same(pin(e.current_source),e.current));check("exactselected:"+e.index,w.full_source===e.current_source&&same(s.source,e.current));
  let forward=e.old_source;for(const [j,edit]of e.ordered_forward_edits.entries()){check("uniqueoldregion:"+e.index+":"+j,forward.split(edit.before).length===2);forward=forward.replace(edit.before,edit.after);regions++;}
  check("wholeforward:"+e.index,forward===e.current_source);
  let reverse=e.current_source;for(const j of e.reverse_order){const edit=e.ordered_forward_edits[j];check("uniquenewregion:"+e.index+":"+j,reverse.split(edit.after).length===2);reverse=reverse.replace(edit.after,edit.before);}
  check("wholereverse:"+e.index,reverse===e.old_source);
  check("allheaderssame:"+e.index,eq(headers(e.old_source),headers(e.current_source)));
  check("auditsunchanged:"+e.index,eq([...e.old_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[...e.current_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1])));
  check("consumption:"+e.index,consumed.has(e.old.git_blob)&&!consumed.has(e.current.git_blob));
  check("noforbiddenproof:"+e.index,!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(e.current_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  const prefix="originals/source_"+e.index+"/";
  check("exactoriginalsource:"+e.index,records.get(prefix+"SOURCE.lean.txt")?.raw_utf8===e.old_source);
  check("exactmeasuredstdout:"+e.index,records.get(prefix+"STDOUT.txt")?.raw_utf8===b.stdout.full_raw);
  check("originalrejected:"+e.index,JSON.parse(records.get(prefix+"RECEIPT.json").raw_utf8).status==="REJECTED");
  bodyChanges.push({index:e.index,module:s.module,old:e.old,current:e.current,regions:e.ordered_forward_edits.map(x=>x.label)});
 }
 for(const [i,d]of [...a.own_declarations,...a.called_project_declarations,...a.inherited_supplier_contracts].entries()){
  const w=whole.get(d.module);check("contractsource:"+i,!!w&&same(w.source,d.source));check("contractbody:"+i,!!w&&w.full_source.includes(d.full_declaration.trimEnd()));if(d.declaration_identity)check("contractpin:"+i,same(pin(d.full_declaration),d.declaration_identity));
 }
 for(const x of a.accepted_external_import_boundary){const y=reg.get(x.module);check("acceptedprovider:"+x.module,y&&same(x.source,y.source)&&x.object.sha256===y.object.sha256&&x.object.bytes===y.object.bytes);}
 for(const x of a.original55_pass_dependencies){const y=reg.get(x.module);check("original55PASSnowadopted:"+x.module,y&&same(x.source,y.source));}
 for(let p=0;p<19;p++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
  const v=(p+1)%10+3+Math.floor((p+b)/10),w=v%10+(v+c)%10,t=w%10+7+Math.floor((w+d)/10),gate=Math.floor((v+c)/10)===0&&[16,18].includes(t);
  const sel=(p===0&&c===1&&d===0)||(p===9&&b===1&&c===1&&d===0)||(p===5&&c===0)||(p===14&&c===0);
  check("finite13:"+[p,b,c,d],!gate||(t===16&&((w===9&&d===0)||w===18)&&sel));
  const v2=(p+1)%10+5+Math.floor((p+b)/10),w2=v2%10+(v2+c)%10,t2=(w2+1)%10+2+Math.floor((w2+d)/10),g2=Math.floor((v2+c)/10)===1&&[3,6,8].includes(t2);
  const good=(t2===3&&((([3,12].includes(p))&&v2===9&&w2===9&&c===1&&d===1)||([4,13].includes(p)&&v2===10&&w2===0&&c===0)||([8,17].includes(p)&&v2===14&&w2===9&&c===1&&d===1)))||(t2===6&&[5,14].includes(p)&&v2===11&&w2===3&&c===1)||(t2===8&&[6,15].includes(p)&&v2===12&&w2===5&&c===1);
  check("finite15:"+[p,b,c,d],!g2||good);
 }
 for(let v=3;v<=9;v++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){const w=2*v+c,y=w%10+8+Math.floor((w+d)/10),g=Math.floor((v+c)/10)===0&&[9,10,14].includes(y),good=(v===3&&c===0)||(v===5&&c===0)||(v===5&&c===1)||(v===7&&c===1);check("finite31middle:"+[v,c,d],!g||good);}
 for(let w=0;w<=9;w++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const u=2*w+a,v=(u+1)%10+3+Math.floor((u+b)/10),g=Math.floor((w+a)/10)===0&&((v===3&&c===0)||(v===5&&c===0)||(v===5&&c===1)||(v===7&&c===1)),sel=(w===0&&a===1)||(w===1&&a===1&&c===1)||(w===4&&a===1&&b===0&&c===0)||(w===5&&a===0)||(w===6&&a===0&&c===1);check("finite31source:"+[w,a,b,c],!g||sel);}
 return{schema:"P196_ROOT_INDEPENDENT_SEMANTIC55_REPAIR_PEER_V1",status:"SOURCE_REVIEW_CLOSED_NATIVE_PENDING",api:"ce37d8a1523303557bef7d116741ace5d18deaa5",index:"2697cad43f979d9a1071e220c00e676665dad0e0",checks,failed_checks:checks.filter(x=>!x.pass),counts:{checks:checks.length,subjects:4,proof_regions:regions,finite_cases:412},source_delta:bodyChanges,bounded_topics:["The repaired Thirteen quotient cases explicitly establish residue and quotient identities before arithmetic elimination.","The Fifteen finite implication introduces every original Fin binder, derives all19x2x2x2 value cases, then uses closed kernel decision; its existing proposition instance and hypotheses are unchanged.","The Eleven repair only completes list-membership normalization, retaining lower bound4 and allowed[1,3,6,8].","The SixFourth two inverse bodies separate small/nine/high quotient cases with the same original natural-number domains and ports.","All69 mathematical headers and47 audits remain unchanged; all8 original rejected identities stay consumed. This four-module successor packet adds no caller assumption or theorem."],native_invocations:0,acceptance:false};
}
