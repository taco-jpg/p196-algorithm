function sourceParts478(){
 const parse=(segment,label)=>{
  const z=segment.indexOf(":=");if(z<0)throw Error("Missing proof separator:"+label);
  const type=segment.slice(0,z).trim(),proof=segment.slice(z+2).trim();
  let depth=0,colon=-1;for(let i=0;i<type.length;i++){if(type[i]==="(")depth++;else if(type[i]===")")depth--;else if(type[i]===":"&&depth===0){colon=i;break;}}
  if(colon<0)throw Error("Missing result colon:"+label);
  const header=type.slice(0,colon).trim(),result=type.slice(colon+1).trim(),args=[];
  let start=-1;depth=0;for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i;depth++;}else if(header[i]===")"){depth--;if(depth===0){const b=header.slice(start+1,i),c=b.indexOf(":");if(c>=0)args.push(...b.slice(0,c).trim().split(/\s+/));}}}
  return{type,header,result,proof,args};
 };
 const declaration=(s,name)=>{
  const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing declaration:"+name);
  const tail=s.slice(m.index+m[0].length),end=tail.search(/^(?:private )?(?:theorem|def|abbrev) |^#print |^end /m);
  const rest=(end<0?tail:tail.slice(0,end)).trim().replace(/\/--[\s\S]*?--?\/\s*$/,"").trim();
  return {...parse(rest,name),declaration:m[0]+" "+rest};
 };
 const examples=s=>[...s.matchAll(/^example\b/gm)].map((m,i,all)=>{const end=all[i+1]?.index??s.indexOf("#print",m.index);return parse(s.slice(m.index+7,end<0?s.length:end).trim(),"example"+i);});
 const balanced=s=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;};
 return{declaration,examples,balanced,normalize:s=>s.replace(/\s+/g," ").trim()};
}

function checkL18PhaseFree478(w,U,P){
 const I=JSON.parse(w.body),get=k=>I.pool[I.roles[k]].body,obs=[],test=(name,pass,detail)=>obs.push({name,pass:!!pass,detail}),norm=P.normalize;
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 test("all_exact_whole_bodies",same(id(w.body),w.record)&&Object.entries(I.pool).every(([sha,v])=>sha===v.record.computed_git_blob&&same(id(v.body),v.record)),"Complete8 direct body input.");
 const s=get("source"),a=get("audit"),old=get("nongrowing_supplier"),grow=get("growing_supplier"),raw=P.declaration(s,"no_l_448918"),canon=P.declaration(s,"numeric_no_l_448918"),es=P.examples(a),first=JSON.parse(get("first"));
 test("first_pair_unchanged",s===first.source.body&&a===first.audit.body,"Original selected pair.");
 test("raw5_full12",JSON.stringify(raw.args)===JSON.stringify(["q","N","hq","hN","hWord"])&&JSON.stringify(canon.args)===JSON.stringify(["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"])&&raw.result==="False"&&canon.result==="False","No phase or additional occurrence argument.");
 test("whole_imported_types",es.length===2&&es.every((x,i)=>norm(x.type)===norm([raw,canon][i].type))&&norm(es[0].proof)==="no_l_448918 q N hq hN hWord"&&norm(es[1].proof)==="numeric_no_l_448918 n t hn ht m l M L hm hl hL hWord","Both whole False queries.");
 test("balanced_full_types",[raw.type,canon.type,...es.map(x=>x.type)].every(P.balanced),"Complete delimiters.");
 test("literal_phase_bit_adapter",P.declaration(s,"bit_one").declaration===P.declaration(old,"bit_one").declaration,"Accepted private adapter copied literally.");
 test("same_canonical_hypotheses",norm(canon.header)===norm(P.declaration(old,"l_448918_forces_growing_predecessor").header),"Same t1/witness/width hypotheses.");
 test("full_ordered_supplier_calls",norm(raw.proof).includes("no_nongrowing_l_448918 q N hq hN hZero h0 h1 h2 h3 h4")&&norm(raw.proof).includes("growing_l_4489_fifth_le_eleven q N hq hN hGrow ⟨h0,h1,h2,h3⟩")&&norm(canon.proof).includes("l_448918_forces_growing_predecessor n t hn ht m l M L hm hl hL hWord"),"Public full10/full6/full12 interfaces.");
 test("growing_interface_binding",JSON.stringify(P.declaration(grow,"growing_l_4489_fifth_le_eleven").args)===JSON.stringify(["q","N","hq","hN","hGrow","hWord"])&&P.declaration(grow,"growing_l_4489_fifth_le_eleven").result==="nextColumns q N 4 ≤ 11","Selected new growth supplier still pending native.");
 test("bounded_map_transport",[0,1,2,3,4].every(i=>canon.proof.includes("hMap "+i+" (hIndex "+i+" (by decide))"))&&canon.proof.includes("Nat.le_trans (by decide : 5 ≤ 8) hM8")&&canon.proof.includes("exact no_l_448918 (columnSum m M) M hmA hM5 hOut"),"Width and complete SAME coefficient transport.");
 test("solver_free_public_composition",!/\bomega\b|\bsorry\b|\badmit\b|\bby_contra\b/.test(raw.proof+canon.proof)&&!/^axiom /m.test(s)&&raw.proof.includes("carry_bounded q N hq.2.2.1 N (Nat.le_refl N)"),"No holes; closed18<=11 contradiction and actual carry bound.");
 return{schema:"p196-phase-free-source-comparison478",selected:I.selected,input:w.record,total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass),observations:obs,scalar_checks:0,provider_replay:0,native:0};
}
