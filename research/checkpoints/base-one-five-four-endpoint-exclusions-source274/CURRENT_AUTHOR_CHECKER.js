function check274Author(i,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,x)=>checks.push({label,pass:!!x});
 const R=new Function(i.type_inputs.reader.text+";return makeTypeReader;")()(),defs={};
 for(const[name,d]of Object.entries(i.type_inputs.definitions))defs[name]=d.expression?{params:d.params,ast:R.parse(d.expression)}:R.defFrom(d.declaration,name);
 const norm=R.normalizer(defs),plain=R.normalizer({}),name="same_selected_base_one_five_excludes_four_endpoints";
 const s=R.declaration(i.source,name),a=R.declaration(i.audit,"literal_"+name),p=R.declaration(i.parent,"same_selected_base_one_five_nonzero_next_ports");
 eq("Original22 public inputs",s.groups.length,22);eq("Full22 audit inputs",a.groups.length,22);eq("Parent22 inputs",p.groups.length,22);
 for(let k=0;k<s.groups.length;k++){eq("Same original input name "+k,s.groups[k].name,p.groups[k].name);eq("Same original input type "+k,plain(s.groups[k].ast),plain(p.groups[k].ast));eq("Full literal input name "+k,a.groups[k].name,s.groups[k].name);eq("Full literal input type "+k,plain(a.groups[k].ast),norm(s.groups[k].ast));}
 ok("Whole273 parent first conjunct",s.resultAst[0]==="op"&&s.resultAst[1]==="∧"&&JSON.stringify(plain(s.resultAst[2]))===JSON.stringify(plain(p.resultAst)));
 eq("Complete full literal result",norm(s.resultAst),plain(a.resultAst));
 eq("Literal exact22 application",a.body.replace(/\s+/g," ").trim(),"by exact P196.Research.OneEightLow111BaseOneFiveFourEndpointExclusions."+name+" "+s.groups.map(x=>x.name).join(" "));
 eq("Sole273 source import",i.source.match(/^import .+$/gm),["import OneEightLow111BaseOneFiveNonzeroNextPortsCore"]);
 eq("Sole274 audit import",i.audit.match(/^import .+$/gm),["import OneEightLow111BaseOneFiveFourEndpointExclusionsCore"]);
 eq("Source2 queries",i.source.split("\n").filter(x=>/^#/.test(x)),["#check "+name,"#print axioms "+name]);
 eq("Audit2 queries",i.audit.split("\n").filter(x=>/^#/.test(x)),["#check literal_"+name,"#print axioms literal_"+name]);
 eq("No omega in public body",/\bomega\b/.test(s.body),false);
 eq("Single whole273 application",(s.body.match(/\bsame_selected_base_one_five_nonzero_next_ports\b/g)||[]).length,1);
 eq("Single SAME phase step",(s.body.match(/\bsame_matched_ancestor_phase_step\b/g)||[]).length,1);
 eq("Single exact scalar helper use",(s.body.match(/\blow100_high000_forces_one\b/g)||[]).length,1);
 ok("Actual j and k linked",s.body.includes("let j := n+1")&&s.body.includes("let k := j+1"));
 ok("Room is projected internally",s.body.includes("change j+1<W at room")&&s.body.includes("have kInside : k<W := room"));
 ok("Original phase uses exact room",s.body.includes("hP room hGrowP hPU baseUpper matched"));
 ok("No additional k+1<W premise",!s.groups.some(x=>x.name==="room"||x.name==="future"));
 ok("Physical next highU",s.body.includes("(row_high U L k hU kL).symm.trans aZero"));
 ok("Physical next highT",s.body.includes("(row_high T L k hT kL).symm.trans bZero"));
 ok("Physical next highR",s.body.includes("(row_high R L k hR kL).symm.trans cZero"));
 ok("Exact lowU projection",s.body.includes("have uLow : carry U k=1 := outU.trans uDiv"));
 ok("Exact lowT projection",s.body.includes("have tLow : carry T k=0 := outT.trans tDiv"));
 ok("Definitional scalar q only",s.body.includes("(R k%10+(R k+cNext)%10)")&&s.body.includes("positive uHigh tHigh rHigh tRow rRow rfl"));
 ok("Scalar forced-one used only as contradiction",s.body.includes("large emission lower forced.1"));
 eq("No HeadTen import",/import .*HeadTen/.test(i.source),false);
 eq("No admitted escape",/\bsorry\b|\badmit\b|\baxiom\b|native_decide/.test(R.strip(i.source)),false);
 const decls=raw=>{const xs=[...raw.matchAll(/^(?:private )?(?:theorem|def) ([^\s(:]+)/gm)].map(m=>({name:m[1],start:m.index}));return xs.map((x,k)=>({name:x.name,raw:raw.slice(x.start,xs[k+1]?.start??raw.length)}));},ds=decls(i.source);
 eq("11 declarations",ds.length,11);
 for(const cp of i.copies)eq("Zero-credit exact copied helper "+cp.name,ds.find(x=>x.name===cp.name)?.raw,cp.raw);
 const reached=new Set();function reach(x){if(!Array.isArray(x))return;if(x[0]==="id"&&defs[x[1]]&&!reached.has(x[1])){reached.add(x[1]);reach(defs[x[1]].ast);}for(const y of x)if(Array.isArray(y))reach(y);}
 s.groups.forEach(g=>reach(g.ast));reach(s.resultAst);eq("Nine reached original project definitions",reached.size,9);ok("Unused UpperMismatch not counted",!reached.has("UpperMismatch"));
 const rows=[];
 for(const old of [4,5])for(let u=old===4?10:12;u<=(old===4?11:14);u++)for(let aa=0;aa<2;aa++)for(let bb=0;bb<2;bb++)for(let cc=0;cc<2;cc++){
  const t=2*u+aa-20,r=2*t+1+bb,numer=2*r+cc,q=old===4?numer:numer-20,natural=q>=0,selected=natural&&(old===4?[2,10]:[6,14]).includes(q);
  rows.push({old,u,t,r,q:natural?q:null,a:aa,b:bb,c:cc,natural,selected,implication:!selected||(aa===0&&bb===0&&cc===0)});
 }
 eq("40 new closed scalar rows",rows.length,40);eq("38 Nat-compatible scalar rows",rows.filter(x=>x.natural).length,38);eq("Four selected endpoints",rows.filter(x=>x.selected).length,4);ok("All four bit-zero implications",rows.every(x=>x.implication));
 return{schema:"p196-source274-current-author-interface-and-structural-checks-v1",comparison_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,source_inputs:s.groups.map(x=>x.name),full_literal_inputs:a.groups.map(x=>x.name),expanded_result_pin:H.fingerprint(JSON.stringify(norm(s.resultAst))),literal_result_pin:H.fingerprint(JSON.stringify(plain(a.resultAst))),copied_helpers:i.copies.map(x=>({name:x.name,origin:x.origin,copy_pin:H.fingerprint(x.raw),new_credit:0})),reached_definitions:[...reached],scalar_evidence:{raw_cells:40,nat_compatible:38,selected_endpoints:4,rows,qualification:"New isolated scalar implications only, not trajectories or native verification."},execution:{native:0,provider:0,old_suite:0,parent_source_suite:0,ref:0}};
}
