function tenThirteenEightCellEvidence(){
 const cell=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 const groups={zero_one_eight:[],one_zero_fourteen:[],one_zero_one_or_ten:[],zero_one_zero_or_four:[],one_zero_ten_or_twelve:[],one_six_thirteen_third:[]},failures=[];
 for(let x=0;x<=18;x++)for(const a of[0,1])for(const b of[0,1]){
  if(cell(x,0,1,8,a,b)){groups.zero_one_eight.push([x,a,b]);if(x!==14||a!==1||b!==0)failures.push(["fixed8",x,a,b]);}
  if(cell(x,1,0,14,a,b)){groups.one_zero_fourteen.push([x,a,b]);if(x!==6||a!==0||b!==1)failures.push(["fixed14",x,a,b]);}
  for(const c of[0,1]){
   if(cell(x,1,0,1+9*c,a,b)){groups.one_zero_one_or_ten.push([x,c,a,b]);if(x!==4*c||a!==0||b!==c)failures.push(["firstfourth",x,c,a,b]);}
   if(cell(x,0,1,4*c,a,b)){groups.zero_one_zero_or_four.push([x,c,a,b]);if(x!==10+2*c||a!==1||b!==0)failures.push(["secondfourth",x,c,a,b]);}
   if(cell(x,1,0,10+2*c,a,b)){groups.one_zero_ten_or_twelve.push([x,c,a,b]);if(x!==4+c||a!==0||b!==1)failures.push(["thirdfourth",x,c,a,b]);}
   if(b===Math.floor((x+c)/10)&&13===(x+a)%10+(5+9*a+b)%10){groups.one_six_thirteen_third.push([x,a,b,c]);if(x!==8+9*b||(x+c)%10<7)failures.push(["lowerbound",x,a,b,c]);}
  }
 }
 return{scope:"Only the six new bounded scalar implications; not a local predecessor graph or an orbit computation.",groups,failures,native_acceptance:false,new_graph_census:false};
}

function checkTenThirteenEightReturn(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=JSON.parse(I.api_file),X=JSON.parse(I.extension_file),PP=JSON.parse(I.parent_api),S=I.source,A=I.audit;
 const parse=s=>{const m=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return m.map((v,i)=>{const end=i+1<m.length?m[i+1].index:s.indexOf("\nend ",v.index);const full=s.slice(v.index,end<0?s.length:end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()+"\n";return{name:v[3],private:!!v[1],full};});};
 const ds=parse(S),pub=ds.filter(x=>!x.private),examples=[...A.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)/gm)];
 add("four exact public declaration names",same(pub.map(x=>x.name),I.names)&&pub.length===4);
 add("source complete Git/SHA/bytes",same(H(S),{bytes:I.source_pin.bytes,sha256:I.source_pin.sha256,git_blob:I.source_pin.git_blob}));
 add("audit complete Git/SHA/bytes",same(H(A),{bytes:I.audit_pin.bytes,sha256:I.audit_pin.sha256,git_blob:I.audit_pin.git_blob}));
 add("exact four complete audit examples",examples.length===4);
 const raws=pub.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":=")));
 for(let i=0;i<4;i++){
  const n=I.names[i],fq=I.module+"."+n,r=raws[i],call=examples[i][2].trim().split(/\s+/);
  add(n+" full source/audit type",r===examples[i][1]&&r===I.raw_types[i]);
  for(const k of["raw_public_types","raw_expanded_types"])add(n+" "+k,P[k][fq]===r);
  for(const k of["full_public_types","full_expanded_types"])add(n+" "+k,P[k][fq]===r.trim());
  add(n+" complete callable and arguments",call[0]===fq&&same(call.slice(1),I.callers[i])&&P.explicit_argument_counts[fq]===I.callers[i].length&&same(P.argument_order[fq],I.callers[i]));
  const hd=r.slice(0,r.indexOf(") :\n")+2),args=[...hd.matchAll(/\(([A-Za-z_][A-Za-z0-9_ ]*) :/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add(n+" complete input binder order",same(args,I.callers[i]));
  add(n+" source and audit axiom request",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 }
 add("four complete inventory maps only",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>Object.keys(P[k]).length===4));
 add("endpoint inventories exact",P.full_type_count===4&&P.full_endpoint_count===4&&P.explicit_imported_types===4);
 add("exact imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 add("strict implicit setting",S.includes("set_option autoImplicit false"));
 add("no proof bypass",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|norm_num)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .+$/gm,"")));
 for(const donor of I.dependencies.literal_donors){
  const d=parse(I[donor.label]);
  for(const n of donor.names)add("literal donor "+n,ds.find(x=>x.name===n)?.full===d.find(x=>x.name===n)?.full);
 }
 add("eighteen literal donors have no new credit",I.dependencies.literal_donors.reduce((s,d)=>s+d.count,0)===18&&I.dependencies.literal_donors.every(d=>d.new_credit===false&&d.imported===false));
 const lower=pub[0].full,actual=pub[1].full,cut=pub[2].full,selection=pub[3].full;
 add("physical lower bound exact actual output inputs",raws[0].includes("L 0 = 1")&&raws[0].includes("L 1 = 6")&&raws[0].includes("L 2 = 13")&&raws[0].includes("7 ≤ nextColumns p L 3"));
 add("reflected fourth bit retained in lower bound",lower.includes("let c := carry p (L-3)")&&lower.includes("7 ≤ (8+9*b+c)%10"));
 add("new third scalar exact quotient and emission",ds.find(d=>d.name==="one_six_thirteen_third_scalar").full.includes("13 = (x+a)%10+(5+9*a+b)%10")&&ds.find(d=>d.name==="one_six_thirteen_third_scalar").full.includes("b = (x+c)/10"));
 add("actual lower bound uses SAME canonical predecessor and join",actual.includes("actual_predecessor k W d")&&actual.includes("rw [hjoin 3 (by omega)] at hbound"));
 const profiles=I.profile_specifications;
 for(const q of profiles){
  const d=ds.find(x=>x.name===q.name).full;
  add(q.name+" complete exterior and carries",d.includes(q.prefix)&&d.includes(q.low)&&d.includes(q.high));
  add(q.name+" excludes the incoming growing width",d.includes("have hng : carry p L = 0")&&d.includes("exact "+q.growth));
  add(q.name+" retains same c fourth scalar",d.includes(q.fourth.name+" (p 3) c")&&d.includes("hc hcell3"));
 }
 add("both c choices are in public obstruction",raws[2].includes("(hc : c ≤ 1)")&&raws[2].includes("1+9*c")&&!raws[2].includes("c = "));
 add("first SAME actual predecessor",cut.includes("actual_predecessor k W d hk hcanon hW"));
 add("second SAME actual predecessor",cut.includes("actual_predecessor (k-1) W p hkP hcanP hW"));
 add("third SAME actual predecessor",cut.includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
 add("all three exact canonical joins consumed",["hjoinP","hjoinQ","hjoinR"].every(n=>[0,1,2,3].every(i=>cut.includes("("+n+" "+i+" (by omega)).trans"))));
 add("all three nongrowing widths restored to W",["hngP","hngQ","hngR"].every(n=>cut.includes("simpa only [nextWidth,if_pos "+n+"]")));
 add("all three low/high histories retained",["P","Q","R"].every(n=>cut.includes("hlow"+n+",hhigh"+n)));
 add("terminal bound uses exact same r clock",cut.includes("actual196_one_six_thirteen_fourth_ge_seven (((k-1)-1)-1) W r hcanR hW"));
 add("both terminal fourth columns bounded by shared c",cut.includes("have hlast : columnSum r W 3 = 4+c"));
 const parent=parse(I.parent_source).find(d=>d.name===X.parent_endpoint),pr=parent.full.slice(("theorem "+parent.name).length,parent.full.indexOf(":=")),F=X.frames[0];
 add("whole 1203-byte parent type retained",pr===X.parent_raw_type&&H(pr).bytes===1203&&PP.raw_public_types[PP.module+"."+X.parent_endpoint]===pr);
 add("whole parent imported audit exact",I.parent_audit.includes("example"+pr+":= by\n  exact "+PP.module+"."+X.parent_endpoint+" "+I.callers[3].join(" ")));
 add("single guard forward and inverse exact",X.frames.length===1&&pr.split(F.before).length===2&&raws[3].split(F.after).length===2&&pr.replace(F.before,F.after)===raws[3]&&raws[3].replace(F.after,F.before)===pr);
 add("22-byte SAME-p guard only",H(raws[3]).bytes-H(pr).bytes===22&&X.insertion_bytes===22&&F.after==="= [1,a,b,c,t] ∧ (a = 1 → b = 1) ");
 add("same full witness returned before guard",selection.includes("hcanP,hadmP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP,?_"));
 add("selector cuts the same canonical p",selection.includes("actual196_ten_thirteen_eight_one_or_ten_impossible (k-1) (W-1) c p")&&selection.includes("hcanP (by omega) hc hp.1"));
 add("remaining b1 and all c choices preserved",raws[3].includes("(a = 1 → b = 1)")&&!raws[3].includes("c = 0")&&!raws[3].includes("a = 0"));
 const E=tenThirteenEightCellEvidence();
 add("all new bounded scalar evidence reproduced",same(E,I.scalar_evidence));
 add("six scalar implication groups",same(Object.values(E.groups).map(a=>a.length),[1,1,2,2,2,8]));
 add("no bounded scalar counterexamples",E.failures.length===0);
 add("both c rows preserved through every new fourth scalar",["one_zero_one_or_ten","zero_one_zero_or_four","one_zero_ten_or_twelve"].every(n=>same(E.groups[n].map(x=>x[1]),[0,1])));
 const physical={[I.dependencies.direct_imports[0].module]:I.foundation_source,[I.dependencies.direct_imports[1].module]:I.prefix_source,utility_source:I.utility_source,obstruction_source:I.obstruction_source,second_scalar_source:I.second_scalar_source,parent_source:I.parent_source,parent_audit:I.parent_audit,parent_api:I.parent_api};
 add("eight ordinary complete dependency leaf bindings",I.dependency_bindings.length===8&&I.dependency_bindings.every(d=>H(physical[d.key]).git_blob===d.entry.sha));
 add("two separate donor genuine reports retained",JSON.parse(I.utility_genuine).schema==="p196-independent-source-api-review-v1"&&JSON.parse(I.obstruction_genuine).schema==="p196-independent-source-api-review-v1");
 add("limited Root scalar consultation disclosed",I.limited_prior_scalar_consultation.from==="/root");
 add("no native or independent acceptance claim",I.native_acceptance===false&&I.lean_execution===false&&I.independent_review===false&&P.native_acceptance===false);
 add("no full a-zero or global exclusion claim",I.global_a_zero_claim===false&&I.uniform_exclusion===false&&I.orbit_occurrence_claim===false&&I.new_graph_census===false);
 return{schema:"p196-author-source-checks-v1",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census:false};
}
