function auditFive58(input,H){
 const C=[],declarations=[],cases=[],partitions=[];
 function ok(name,pass,detail){C.push({name,pass:!!pass,...(detail||{})});if(!pass)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const ix=input.index.value,prior=input.prior.value,S=input.selection.value,D=input.census.value;
 const codes=[...new Set(S.used_bad_codes.map(v=>v-200*((Math.floor(v/100)>>1)&1)))].sort((a,b)=>a-b),rejected=new Set(D.rejected);
 ok("1963 saved raw bad codes",S.used_bad_codes.length===1963&&new Set(S.used_bad_codes).size===1963);
 ok("1737 normalized boundaries",codes.length===1737&&ix.finite_cases===1737);
 ok("608 assignments each",ix.assignments_per_case===19*2**5);
 const occ=S.levels.flatMap(l=>l.closed.map(x=>x[3]));
 ok("2551 recorded exclusions",occ.length===2551);
 ok("exact recorded used code union",eq([...new Set(occ)].sort((a,b)=>a-b),S.used_bad_codes));
 for(const v of S.used_bad_codes){
  ok("saved zero-outdegree "+v,rejected.has(v)&&D.outdegree[v]===0&&D.witness[v]===-1);
  const n=v-200*((Math.floor(v/100)>>1)&1);
  ok("U-low omitted consistently "+v,D.outdegree[n]===0&&D.outdegree[n+200]===0);
 }
 function boundary(v){const b=Math.floor(v/100);return[9,8,7,6,5,4,3,2,0].map(k=>(b>>k)&1).concat([Math.floor(v%100/10),v%10]);}
 function code(z){return 100*(512*z[0]+256*z[1]+128*z[2]+64*z[3]+32*z[4]+16*z[5]+8*z[6]+4*z[7]+z[8])+10*z[9]+z[10];}
 function parse(src,module){
  const ms=[...src.matchAll(/^(theorem|lemma|def|abbrev|inductive|structure)\s+([A-Za-z0-9_'.]+)/gm)],ns=/^namespace\s+(\S+)/m.exec(src)[1];
  return ms.map((m,i)=>{
   let full=src.slice(m.index,ms[i+1]?.index??src.length);
   const stops=[full.indexOf("\n#print "),full.indexOf("\nend "),full.indexOf("\n/--"),full.indexOf("\n/-!")].filter(x=>x>=0);
   if(stops.length)full=full.slice(0,Math.min(...stops));full=full.trimEnd();
   let k=full.indexOf(":="),skip=2;
   if(["structure","inductive"].includes(m[1])){k=full.indexOf(" where");skip=1;}
   else if(k<0&&full.includes("\n  | ")){k=full.indexOf("\n  | ");skip=0;}
   const type=k<0?full:full.slice(0,k).trimEnd(),body=k<0?null:full.slice(k+skip).trim();
   return{module,name:m[2],qualified:ns+"."+m[2],kind:m[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:body===null?null:H.pin(body)};
  });
 }
 function tree(rs,leaf){
  if(rs.length===1)return{...leaf(rs[0]),rows:rs};
  const m=Math.floor(rs.length/2),l=tree(rs.slice(0,m),leaf),r=tree(rs.slice(m),leaf);
  return{expr:".branch "+rs[m].canonical+" ("+l.expr+") ("+r.expr+")",proof:"⟨"+l.proof+", "+r.proof+"⟩",rows:[...l.rows,...r.rows],pivot:rs[m].canonical,l,r};
 }
 function find(t,c){if(!t.l)return t.rows[0].canonical===c;return find(c<t.pivot?t.l:t.r,c);}
 let prints=0,insertions=0;
 for(const f of ix.files){
  const r=input.sources[f.git_blob],old=prior.files.find(x=>x.module===f.module),ot=input.sources[old.git_blob].text;
  ok("complete current source "+f.module,eq(H.pin(r.text),pin(f)));
  ok("complete prior source "+f.module,eq(H.pin(ot),pin(old)));
  declarations.push(...parse(r.text,f.module));
  const count=[...r.text.matchAll(/^#print axioms\s+/gm)].length;
  prints+=count;ok("exact prints "+f.module,count===f.print_axioms);
  ok("no unsafe or admitted source "+f.module,!/\bsorry\b|\badmit\b|\baxiom\s|native_decide|#eval|#reduce|unsafe/.test(r.text));
  if(f.module.includes("FinitePart")){
   const count=[...r.text.matchAll(/  unfold CaseClosed\n/g)].length;insertions+=count;
   ok("whole source inverse "+f.module,r.text.replaceAll("  unfold CaseClosed\n","")===ot);
   const a=parse(ot,f.module),b=parse(r.text,f.module);
   ok("all declaration names/types exact "+f.module,eq(a.map(x=>[x.name,x.type]),b.map(x=>[x.name,x.type])));
   for(let j=0;j<a.length;j++)ok("only named predicate proof repair "+f.module+"."+a[j].name,
    a[j].full===b[j].full||b[j].full.replace("  unfold CaseClosed\n","")===a[j].full);
  }else ok("unchanged defs/tree/aggregate "+f.module,r.text===ot);
 }
 ok("58 source files",ix.files.length===58);
 ok("59 axiom commands",prints===59);
 ok("1737 exact insertions",insertions===1737);
 const groups=[];
 for(let p=0;p<55;p++){
  const id=String(p).padStart(2,"0"),module="P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart"+id;
  const f=ix.files.find(x=>x.module===module),src=input.sources[f.git_blob].text;
  const rows=codes.slice(p*32,p*32+32).map((canonical,j)=>({canonical,index:p*32+j,boundary:boundary(canonical),name:"b"+String(p*32+j).padStart(4,"0"),theorem:"case"+String(p*32+j).padStart(4,"0")+"_closed"}));
  const got=[...src.matchAll(/^def b(\d{4}) : Boundary := ⟨([0-9, ]+)⟩$/gm)].map(m=>({index:Number(m[1]),boundary:m[2].split(",").map(x=>Number(x.trim()))}));
  ok("partition grouping "+id,eq(ix.grouping[p],{part:id,module,start:p*32,count:rows.length,first_code:rows[0].canonical}));
  ok("partition row count "+id,got.length===rows.length);
  for(let j=0;j<rows.length;j++){
   const row=rows[j];
   ok("full literal Boundary "+row.index,got[j].index===row.index&&eq(got[j].boundary,row.boundary));
   ok("boundary code "+row.index,code(got[j].boundary)===row.canonical);
   ok("boundary domains "+row.index,row.boundary.length===11&&row.boundary.slice(0,9).every(x=>x===0||x===1)&&row.boundary.slice(9).every(x=>x>=0&&x<=9));
   cases.push({...row,module,raw_used_codes:S.used_bad_codes.filter(v=>v-200*((Math.floor(v/100)>>1)&1)===row.canonical)});
  }
  const tr=tree(rows,x=>({expr:".leaf "+x.name,proof:x.theorem}));
  let expected="import P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree\n\nnamespace W20ScalarT240.ClockZeroFiveRowCellFinite.Part"+id+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  for(const row of rows)expected+="def "+row.name+" : Boundary := ⟨"+row.boundary.join(", ")+"⟩\n\ntheorem "+row.theorem+" : CaseClosed "+row.name+" := by\n  unfold CaseClosed\n  decide +kernel\n\n";
  expected+="def tree : CaseTree :=\n  "+tr.expr+"\n\ntheorem tree_closed : tree.AllClosed := by\n  exact "+tr.proof+"\n\n#print axioms tree_closed\nend W20ScalarT240.ClockZeroFiveRowCellFinite.Part"+id+"\n";
  ok("independent whole source reconstruction "+id,src===expected);
  for(const row of rows)ok("static tree leaf path "+row.index,find(tr,row.canonical));
  partitions.push({module,source:pin(f),first:p*32,count:rows.length,tree:tr.expr,proof:tr.proof});
  groups.push({part:id,canonical:rows[0].canonical});
 }
 const aggregate=ix.files.at(-1),as=input.sources[aggregate.git_blob].text;
 const treeAll=tree(groups,g=>({expr:"Part"+g.part+".tree",proof:"Part"+g.part+".tree_closed"}));
 ok("whole aggregate tree",as.includes("def selectedTree : CaseTree :=\n  "+treeAll.expr+"\n\n"));
 ok("whole aggregate proof",as.includes("theorem selected_tree_closed : selectedTree.AllClosed := by\n  exact "+treeAll.proof+"\n\n"));
 ok("55 exact aggregate imports",eq([...as.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),ix.grouping.map(x=>x.module)));
 for(const g of groups)ok("aggregate leaf path "+g.part,find(treeAll,g.canonical));
 ok("3597 full declarations",declarations.length===3597);
 ok("fifth root remains conditional",eq([S.roots[4].V,S.roots[4].K,S.roots[4].x,S.roots[4].y,S.roots[4].c24_required],[10,1,3,15,1]));
 ok("first4 scopes unconditional",S.roots.slice(0,4).every(x=>x.c24_required===null));
 ok("first empty level51",S.levels.find(x=>x.nodes.length===0).phase===51);
 ok("recorded no model or selector replay",S.old_model_calls===0&&S.old_selector_replays===0&&S.Lean_invocations===0);
 return{schema:"p196-five-cell-selected58-independent-comparison-v1",status:"PASS_COMPLETE_SOURCE_MATH_API_DATA_NOT_INVOKED",index:input.index.pin,prior:input.prior.pin,selection:input.selection.pin,census:input.census.pin,checks:C,passed:C.length,failed:0,declarations,cases,partitions,
 counts:{sources:58,declarations:declarations.length,finite_cases:cases.length,parts:55,prints,insertions,raw_codes:S.used_bad_codes.length,assignments_per_case:608},
 execution:{census:0,selector:0,transition_model:0,cell_arithmetic_evaluations:0,Lean:0},
 qualification:"Source and saved-record review only. The selected local Boundary statements remain uninvoked; no cap existence or native acceptance is inferred. The fifth future root retains c24=1."};
}
