function reviewFinite(files,data,parseDecl) {
 const ns="W20ScalarT240.Terminal22TenOneEightEighteenNextColumn",stem="P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumn";
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let checks=0;
 const ck=(p,m)=>{checks++;if(!p)throw Error(m);};
 const index=new Map(files.map(f=>[f.module,f])),ordered=new Map(),records=[],partitions=[];
 const head=im=>im.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
 const end="\nend "+ns+"\n";
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;};
 function parseTree(t) {
  let pos=0;
  const ws=()=>{while(/\s/.test(t[pos]||"")&&pos<t.length)pos++;};
  const token=x=>{ws();ck(t.slice(pos,pos+x.length)===x,"tree token "+x);pos+=x.length;};
  function go(){
   ws();if(t.slice(pos,pos+6)===".empty"){pos+=6;return [];}
   token("(.node");const l=go();ws();ck(t[pos]==="[","tree row");
   const stop=t.indexOf("]",pos);ck(stop>=0,"closed row");
   const q=JSON.parse(t.slice(pos,stop+1));pos=stop+1;
   const r=go();token(")");ck(Math.abs(l.length-r.length)<=1,"balanced node");
   return l.concat([q],r);
  }
  const out=go();ws();ck(pos===t.length,"whole tree parsed");return out;
 }
 function take(suffix,expected,imports,kind){
  const f=index.get(stem+suffix);ck(!!f,"file "+suffix);
  ck(f.text===expected,"entire source "+suffix);
  const ds=parseDecl(f.text),prints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ck(!/^(axiom|opaque|unsafe|noncomputable|initialize)\b/m.test(f.text)&&!/\b(sorry|admit|native_decide)\b/.test(f.text),"no admission "+suffix);
  ck(prints.every(p=>ds.some(d=>d.name===p&&d.kind==="theorem")),"exact public prints "+suffix);
  records.push({module:f.module,path:f.path,source:f.pin,kind,imports,prints:prints.map(p=>ns+"."+p),fullSourceExact:true,declarations:ds});
  return ds;
 }
 for(const L of data.levels){
  const rows=L.nodes.map(n=>n.row).slice().sort(cmp);ordered.set(L.phase,rows);
  const f=index.get(stem+"Tree"+L.phase),ds=parseDecl(f.text);
  ck(ds.length===2,"two tree declarations");
  ck(ds[0].type==="def pTree"+L.phase+" : PrefixTree","tree type");
  ck(ds[1].type==="def pAt"+L.phase+" : List (List Nat)"&&ds[1].body==="members pTree"+L.phase,"member type/body");
  ck(eq(parseTree(ds[0].body),rows),"entire saved tree members "+L.phase);
  let prev=null;
  for(const q of rows){
   ck(q.every(x=>Number.isInteger(x)&&0<=x&&x<=18),"tree alphabet");
   const key=q.reduce((a,x)=>19n*a+BigInt(x),0n);
   ck(prev===null||prev<key,"strict exact Nat-key order");prev=key;
   ck(q.length===L.nodes[0].row.length,"uniform tree width");
  }
  const im=["P196.W20ScalarT240.PrefixTreeMembership"];
  take("Tree"+L.phase,head(im)+ds[0].full+"\n\n"+ds[1].full+"\n"+end,im,"literal_tree");
 }
 let parts=0,groups=0;
 for(let s=22;s<45;s++){
  const rows=ordered.get(s),chunks=[];
  for(let i=0;i<rows.length;i+=32)chunks.push(rows.slice(i,i+32));
  const rowNames=chunks.map((_,i)=>"rows"+s+"_"+String(i).padStart(3,"0"));
  const partNames=chunks.map((_,i)=>"part"+s+"_"+String(i).padStart(3,"0"));
  const groupImports=[];
  for(let base=0;base<chunks.length;base+=8){
   const suffix="Parts"+s+"_"+String(base/8).padStart(2,"0"),im=[stem+"Guards",stem+"Tree"+s,stem+"Tree"+(s+1)];
   groupImports.push(stem+suffix);groups++;
   let text=head(im);
   for(let i=base;i<Math.min(base+8,chunks.length);i++){
    text+="def "+rowNames[i]+" : List (List Nat) := "+JSON.stringify(chunks[i])+"\n\n";
    text+="theorem "+partNames[i]+" : treeStepClaim "+s+" "+rowNames[i]+" pTree"+(s+1)+" (extendedGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n#print axioms "+partNames[i]+"\n\n";
    partitions.push({phase:s,index:i,name:rowNames[i],theorem:partNames[i],rowStart:i*32,rowEnd:Math.min((i+1)*32,rows.length),rows:chunks[i],sourceRowsExact:true,allFin2CarryChoices:true,onlyPremises:["partialEdgeB","extendedGuard"]});parts++;
   }
   take(suffix,text+end,im,"partition");
  }
  let text=head(groupImports);
  text+="theorem partition"+s+" : pAt"+s+"="+rowNames.join(" ++ ")+" := by\n  decide +kernel\n\n";
  text+="theorem step"+s+" : treeStepClaim "+s+" pAt"+s+" pTree"+(s+1)+" (extendedGuard "+(s+1)+") := by\n  intro c\n  rewrite [partition"+s+"]\n";
  text+=rowNames.length===1?"  exact "+partNames[0]+" c\n":"  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+partNames.map(n=>n+" c").join(",")+"⟩\n";
  text+="\n#print axioms partition"+s+"\n#print axioms step"+s+"\n";
  take("Step"+s,text+end,groupImports,"complete_step");
 }
 const sim=[stem+"Guards",stem+"Tree22"];
 take("Seeds",head(sim)+"theorem seed_extension_mem : ∀ x : Fin 19, seed ++ [x.val] ∈ pAt22 := by\n  decide +kernel\n\n#print axioms seed_extension_mem\n"+end,sim,"all19_seed_cover");
 const fim=[stem+"Seeds",...Array.from({length:23},(_,i)=>stem+"Step"+(i+22))];
 take("Finite",head(fim)+"theorem empty45 : pAt45=[] := by\n  rfl\n\n#print axioms empty45\n"+end,fim,"empty45");
 const guard=index.get(stem+"Guards"),gd=parseDecl(guard.text);
 ck(gd.length===2&&gd[0].name==="extendedGuard"&&gd[1].name==="seed","guard declaration set");
 ck(gd[0].type==="def extendedGuard (s : Nat) (q : List Nat) : Bool"&&gd[0].body==="Terminal22TenOneTwoSevenCut.targetGuard s (q.take (q.length-1))","exact inherited prefix guard");
 ck(eq(JSON.parse(gd[1].body),data.seed),"exact seed literal");
 records.push({module:guard.module,path:guard.path,source:guard.pin,kind:"frozen_guard",imports:["P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards","P196.W20ScalarT240.PrefixTreeMembership"],prints:[],fullSourceExact:true,declarations:gd});
 ck(records.length===100&&new Set(records.map(r=>r.module)).size===100&&parts===288&&groups===50,"complete100/288/50");
 const decls=records.flatMap(r=>r.declarations);
 ck(decls.length===674&&new Set(decls.map(d=>d.name)).size===674,"all674 unique complete declarations");
 const prints=records.flatMap(r=>r.prints);ck(prints.length===336,"all336 exact prints");
 const visiting=new Set(),done=new Set();
 const rm=new Map(records.map(r=>[r.module,r]));
 function visit(m){if(done.has(m)||!rm.has(m))return;ck(!visiting.has(m),"acyclic imports");visiting.add(m);for(const d of rm.get(m).imports)visit(d);visiting.delete(m);done.add(m);}
 for(const r of records)visit(r.module);
 return {schema:"p196-next-column-finite-full-source-review-v1",status:"PASS_STATIC_COMPLETE_SOURCES_NATIVE_NOT_INVOKED",checks,counts:{sources:records.length,declarations:decls.length,prints:prints.length,parts,groups,trees:24,steps:23},records,partitions,exactImportGraph:records.map(r=>({module:r.module,imports:r.imports})),formulaOrKernelEvaluations:0};
}