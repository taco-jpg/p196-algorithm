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

function checkL9L14Root478(inputWrapper,U,P){
 const I=JSON.parse(inputWrapper.body),obs=[],check=(name,ok,detail)=>obs.push({name,pass:!!ok,detail});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const get=r=>I.pool[I.roles[r]].body,D=P.declaration,norm=P.normalize;
 check("complete_input_identity",same(id(inputWrapper.body),inputWrapper.record),"Immutable peer input.");
 check("all_whole_operand_identities",Object.entries(I.pool).every(([sha,w])=>sha===w.record.computed_git_blob&&same(id(w.body),w.record)),"Whole direct bodies; no mathematical execution.");
 const s=get("source"),a=get("audit"),p=get("parent"),raw=D(s,"nongrowing_l_nine_fourteen_profile"),actual=D(s,"l_four_four_eight_nine_fourteen_parents"),es=P.examples(a),manual=JSON.parse(get("peer_manual")),map=JSON.parse(get("map")),first=JSON.parse(get("first"));
 check("exact_original_pair_preserved",first.source.body===s&&first.audit.body===a&&same(I.selected.source,I.pool[I.roles.source].record)&&same(I.selected.audit,I.pool[I.roles.audit].record),"No selected edit after first.");
 check("raw6_canonical12",JSON.stringify(raw.args)===JSON.stringify(["q","N","hq","hN","hZero","hWord"])&&JSON.stringify(actual.args)===JSON.stringify(["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]),"All ordered operands.");
 check("full_imported_audits",es.length===2&&es.every((e,i)=>norm(e.type)===norm([raw,actual][i].type))&&norm(es[0].proof)==="nongrowing_l_nine_fourteen_profile q N hq hN hZero hWord"&&norm(es[1].proof)==="l_four_four_eight_nine_fourteen_parents n t hn ht m l M L hm hl hL hWord","Complete statements.");
 check("balanced_complete_interfaces",[raw.type,actual.type,...es.map(e=>e.type)].every(P.balanced),"Full public/audit delimiters.");
 check("eight_literal_donor_declarations",manual.literal_donor.helpers.length===8&&manual.literal_donor.helpers.every(name=>D(s,name).declaration===D(p,name).declaration),"Exact donor text; no proof replay.");
 check("minimal_accepted_import",s.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing","Accepted L18 supplier only.");
 check("three_new_bounded_scalars",manual.new_scalar_assessment.length===3&&manual.new_scalar_assessment.every(row=>{const d=D(s,row.name);return d.header.includes("x ≤ 18")&&d.header.includes("c ≤ 1")&&d.header.includes("b ≤ 1")&&d.args.length>=8;}),"Explicit coefficient18/carry bounds; no scalar enumeration.");
 check("all_seven_correlations",JSON.stringify(map.rows.map(r=>[r.L[3],r.L[4],r.M[3],r.M[4],r.low4,r.back4,r.low5,r.back5]))===JSON.stringify(manual.expected_rows),"Seven manually assessed rows.");
 check("excluded_supplier_full10",norm(raw.proof).includes("no_nongrowing_l_448918 q N hq hN hZero h0 h1 h2 h3 h4"),"Complete public supplier.");
 check("canonical_age_and_map",actual.header.includes("1 ≤ t")&&actual.header.includes("0 < n")&&actual.result.includes("nextWidth (columnSum m M) M = L")&&actual.result.includes("∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i")&&actual.proof.includes("one_step_clock t ht"),"SAME witnesses,t1,full map.");
 check("unrestricted_growing_branch",norm(actual.result).endsWith("(carry (columnSum m M) M = 1 ∧ L = M + 1))")&&actual.proof.includes("Or.inr ⟨hGrow,hML.symm⟩"),"No growing coefficient restriction.");
 check("bounds_and_safe_proof_assembly",raw.proof.includes("hq.2.2.1 a (hIndex a ha)")&&raw.proof.includes("(hDigit 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)")&&!/\bomega\b|\bby_contra\b|\bsorry\b|\badmit\b/.test(raw.proof+actual.proof)&&!/^axiom /m.test(s),"Actual operands bounded; no public solver, holes or axioms.");
 return{schema:"p196-independent-source-comparison478",selected:I.selected,input:inputWrapper.record,total:obs.length,passed:obs.filter(o=>o.pass).length,failed:obs.filter(o=>!o.pass),observations:obs,scalar_enumeration:0,old_comparison_replay:0,native:0};
}
