function reviewFiveRepairs(subjects,pin){
 const checks=[],modules=[],counts={old_declarations:0,new_private_certificates:0,public_types:0,regions:0};
 function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail?{detail}:{})});if(!ok)throw Error(name);}
 function decls(s){const ms=[...s.matchAll(/^(?:(private)\s+)?(theorem|def|abbrev|lemma)\s+([A-Za-z0-9_'.]+)\b/gm)],out=new Map();for(let i=0;i<ms.length;i++){const m=ms[i];let e=i+1<ms.length?ms[i+1].index:s.length;const tail=s.slice(m.index,e),ctl=tail.slice(m[0].length).search(/^(?:import|namespace|end|open|set_option|#print)\b/m);if(ctl>=0)e=m.index+m[0].length+ctl;const text=s.slice(m.index,e).trim();ck("Unique declaration "+m[3],!out.has(m[3]));out.set(m[3],{name:m[3],private:!!m[1],kind:m[2],text});}return out;}
 function type(d){const m=/:=\s*by\b/.exec(d.text);if(!m)throw Error("No proof delimiter "+d.name);return d.text.slice(0,m.index).trim();}
 function literals(d){const m=/:=\s*(\[[\s\S]*\])\s*$/.exec(d.text);if(!m)throw Error("Literal definition "+d.name);return JSON.parse(m[1]);}
 for(const s of subjects){
  const old=s.old,current=s.current,delta=s.delta,a=decls(old),b=decls(current),record={module:delta.module,original:pin(old),current:pin(current),old_declarations:[],public_types:[],new_closed_claims:[],group_proofs:[],local_repairs:[]};
  ck(delta.module+" original identity",pin(old).git_blob===delta.original_source.git_blob);ck(delta.module+" current identity",pin(current).git_blob===delta.current_source.git_blob);
  let rebuilt=old;for(const op of delta.operations){ck(delta.module+" unique before "+op.name,rebuilt.split(op.before).length===2);rebuilt=rebuilt.replace(op.before,op.after);counts.regions++;}
  ck(delta.module+" full forward transform",rebuilt===current);
  let inverse=current;for(const op of [...delta.operations].reverse()){ck(delta.module+" unique inverse "+op.name,inverse.split(op.after).length===2);inverse=inverse.replace(op.after,op.before);}ck(delta.module+" full inverse",inverse===old);
  for(const re of [/^import .*$/gm,/^set_option .*$/gm,/^open .*$/gm,/^namespace .*$/gm,/^#print axioms .*$/gm])ck(delta.module+" unchanged command "+re.source,JSON.stringify(old.match(re))===JSON.stringify(current.match(re)));
  ck(delta.module+" no proof escape",!/\b(?:sorry|admit|native_decide|unsafe|sorryAx)\b|^\s*axiom\s/m.test(current));
  const allowedChanged=new Set(delta.kind==="NineLongStep52"?delta.operations.map(op=>/private theorem (\w+_step)/.exec(op.before)[1]):["Four","Six"].includes(delta.kind)?delta.operations.map(op=>op.name):[]);
  for(const [name,x]of a){const y=b.get(name);ck(delta.module+" retained "+name,!!y&&x.kind===y.kind&&x.private===y.private);counts.old_declarations++;
    if(x.kind==="theorem"&&!x.private){ck(delta.module+" public full type "+name,type(x)===type(y));record.public_types.push({name,original:type(x),current:type(y)});counts.public_types++;}
    if(["Five","Seven"].includes(delta.kind)&&x.text!==y.text){let zz=x.text;for(const op of delta.operations)zz=zz.replace(op.before.trimEnd(),op.after.trimEnd());ck(delta.module+" local theorem delta "+name,zz===y.text);record.local_repairs.push({name,original:x.text,current:y.text});}
    else if(!allowedChanged.has(name)){ck(delta.module+" unchanged complete declaration "+name,x.text===y.text);record.old_declarations.push({name,text:x.text});}
    else{ck(delta.module+" unchanged grouped type "+name,type(x)===type(y));record.group_proofs.push({name,old_type:type(x),new_type:type(y),new_body:y.text});}
  }
  if(["Four","Six"].includes(delta.kind)){
   const horizon=delta.kind==="Four"?12:20;
   for(const op of delta.operations){const match=/private theorem (checkedLatePart(\d+))/.exec(op.before);ck(delta.module+" group syntax "+op.name,!!match);const name=match[1],part="latePart"+match[2],rows=literals(a.get(part));const beforeExpected=`private theorem ${name} :\n    ${part}.all (fun q => decide (cyclicPrefixChainB ${horizon} 53 q = false)) = true := by\n  decide +kernel`;ck(delta.module+" original group meaning "+name,a.get(name).text===beforeExpected);
    for(let j=0;j<rows.length;j++){const row=JSON.stringify(rows[j]),n=name+"Row"+j,expected=`private theorem ${n} :\n    decide (cyclicPrefixChainB ${horizon} 53 ${row} = false) = true := by\n  decide +kernel`,got=b.get(n);ck(delta.module+" exact closed row "+n,!!got&&got.text===expected&&got.private);record.new_closed_claims.push({name:n,row:rows[j],actual:got.text,expected});}
    const expected=`${type(a.get(name))} := by\n  apply List.all_eq_true.mpr\n  intro q hq\n  simp only [${part}, List.mem_cons, List.not_mem_nil, or_false] at hq\n  rcases hq with ${rows.map(()=>"rfl").join(" | ")}\n${rows.map((_,j)=>"  · exact "+name+"Row"+j).join("\n")}`;
    ck(delta.module+" exhaustive row reconstruction "+name,b.get(name).text===expected);
   }
  }else if(delta.kind==="NineLongStep52"){
   for(const op of delta.operations){const m=/private def (part\d+) : List \(List Nat\)/.exec(op.before);ck(delta.module+" part syntax "+op.name,!!m);const part=m[1],name=part+"_step",rows=literals(a.get(part));ck(delta.module+" old step type "+name,type(a.get(name))===`private theorem ${name} :\n    treeStepClaim 52 ${part} lTree53 (longGuard 53)`);
    for(let j=0;j<rows.length;j++)for(let c=0;c<2;c++){const row=JSON.stringify(rows[j]),n=`${part}_row${String(j).padStart(3,"0")}_c${c}`,target=`((partialRaw 52 ${row} ${c}).drop (advance 52))`,expected=`private theorem ${n} :\n    decide (partialEdgeB 52 ${row} ${target} ${c} = true →\n      longGuard 53 ${target} = true →\n      contains ${target} lTree53 = true) = true := by\n  decide +kernel`,got=b.get(n);ck(delta.module+" exact row/carry "+n,!!got&&got.text===expected&&got.private);record.new_closed_claims.push({name:n,row:rows[j],carry:c,actual:got.text,expected});}
    const head=`${type(a.get(name))} := by\n  intro c\n  have hc : c.val=0 ∨ c.val=1 := by\n    have hlt := c.isLt\n    omega\n  apply List.all_eq_true.mpr\n  intro q hq\n  simp only [${part}, List.mem_cons, List.not_mem_nil, or_false] at hq\n  rcases hq with ${rows.map(()=>"rfl").join(" | ")}`;
    const body=rows.map((_,j)=>{const n=`${part}_row${String(j).padStart(3,"0")}`;return `  · rcases hc with hc | hc\n    · simpa only [hc] using ${n}_c0\n    · simpa only [hc] using ${n}_c1`;}).join("\n");
    ck(delta.module+" exhaustive Fin2 and rows "+name,b.get(name).text===head+"\n"+body);
   }
  }else{
   ck(delta.module+" exactly one local prefix repair",delta.operations.length===1&&delta.operations[0].name==="prefix12");
   const value=delta.kind==="Five"?5:7,op=delta.operations[0],expected=`  have prefix12 : (Q 20).take 12=[12,15,9,3,3,14,2,16,15,15,9,${value}] := by\n    have prefix11 : (Q 20).take 11=[12,15,9,3,3,14,2,16,15,15,9] := back.1\n    have coefficient11 : (Q 20).getD 11 0=${value} := h${value}\n    have extended := take_succ_getD (Q 20) 11\n      (by rw [hlen 20 (by decide)]; exact Nat.lt_of_lt_of_le (by decide : 11<12) hw12)\n    change (Q 20).take 12=(Q 20).take 11 ++ [(Q 20).getD 11 0] at extended\n    rw [prefix11,coefficient11] at extended\n    exact extended\n`;
   ck(delta.module+" explicit correct same-Q extension",op.after===expected);
  }
  const added=[...b.values()].filter(x=>!a.has(x.name));ck(delta.module+" all new declarations are closed private certificates",added.length===record.new_closed_claims.length&&added.every(x=>x.private&&x.kind==="theorem"&&record.new_closed_claims.some(y=>y.name===x.name)));
  counts.new_private_certificates+=added.length;modules.push(record);
 }
 ck("Exactly five subjects",modules.length===5);ck("Exactly98 regions",counts.regions===98);ck("Exactly1370 new certificates",counts.new_private_certificates===1370);ck("Exactly16 public full types",counts.public_types===16);
 return {schema:"p196-five-repair-independent-comparison-v1",status:"PASS_FULL_SOURCE_API_STRUCTURE_ONLY_NOT_INVOKED",checks,counts,modules,qualification:"Only exact source strings, complete declarations, literal row lists, symbolic carry exhaustiveness and unchanged APIs are compared. No transition model, original proof, or Lean kernel is evaluated."};
}
