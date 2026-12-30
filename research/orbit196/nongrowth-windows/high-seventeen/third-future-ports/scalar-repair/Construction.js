function build222ScalarRepair(original,accepted,U) {
 const id=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const need=(p,s)=>{if(!p)throw Error(s);};
 const publicMatches=[...original.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)];
 need(publicMatches.length===7,"seven public theorems");
 const defs=[...accepted.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];
 const donorBlock=n=>{const ix=defs.findIndex(x=>x[1]===n);need(ix>=0,"donor "+n);return accepted.slice(defs[ix].index,ix+1<defs.length?defs[ix+1].index:accepted.length).trimEnd()+"\n\n";};
 const donorNames=["ScalarColumn","scalar_column_of_equations","scalar_growing_index","scalar_nongrowing_index","back_bit","growing_balance","nongrowing_balance","column_constraints"];
 const indices=`private theorem scalar_future_indices (N i : Nat)
    (hi : 0 < i) (hRoom : i+1 < N) :
    i-1 < N ∧ i < N ∧ i < N+1 ∧ i-1 < N+1 ∧ i-1+1=i := by
  omega

private theorem scalar_corridor_indices (L i : Nat) (hRoom : i+1 < L) :
    i < L ∧ i+1 < L ∧ i < L+1 ∧ i+1 < L+1 ∧
    i < L+2 ∧ i+1 < L+2 ∧ 0 < i+1 ∧ (i+1)-1=i := by
  omega

`;
 const preface=`/-!
SOURCE_ONLY_REPAIR222_UNCOMPILED. All seven public statements, imports, options,
queries and the complete imported audit are preserved. The accepted full61
scalar organization is reused for the shared carry/index bridges. Each public
arithmetic tail is moved without logical change into a private theorem over
scalar Nat values and the exact column/balance hypotheses. No public proof calls
omega or unfolds a carry function in an arithmetic solver. This source-only
repair has no native acceptance or measured performance claim. The original
failed1200-second scope remains charged separately.
-/

`;
 const helperStart=original.indexOf("private theorem back_bit");
 const firstPublic=publicMatches[0].index;
 const helperNew=preface+donorNames.map(donorBlock).join("")+indices;
 const originalDecls=publicMatches.map((m,j)=>{
   const start=m.index,proofStart=original.indexOf(":= by",start);
   const end=original.indexOf("#print axioms "+m[1],proofStart);
   need(proofStart>=0&&end>proofStart,"public boundaries "+m[1]);
   const header=original.slice(start,proofStart);
   let depth=0,begin=-1,groups=[],colon=-1;
   for(let i=("theorem "+m[1]).length;i<header.length;i++){const c=header[i];if(c==="("){if(depth===0)begin=i;depth++;}else if(c===")"){depth--;if(depth===0)groups.push(header.slice(begin,i+1));}else if(c===":"&&depth===0){colon=i;break;}}
   need(colon>=0,"result colon");
   const binderMap={};for(const g of groups){const k=g.slice(1,g.indexOf(":")).trim();if(!k.includes(" "))binderMap[k]=g.slice(g.indexOf(":")+1,-1).trim();}
   return {name:m[1],start,end,header,proof:original.slice(proofStart+5,end),groups,binderMap,result:header.slice(colon+1).trim(),arity:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).length};
 });
 const wapp=(w,off)=>off===0?w+" i":w+" (i"+(off>0?"+":"")+off+")";
 const carr=(w,off)=>"carry "+w+" "+(off===0?"i":"(i"+(off>0?"+":"")+off+")");
 const back=(w,L,off)=>"backCarry "+w+" "+L+" "+(off===0?"i":"(i"+(off>0?"+":"")+off+")");
 const col=(name,w,L,off=0)=>({name,type:"ScalarColumn ("+wapp(w,off)+") ("+carr(w,off)+") ("+carr(w,off+1)+") ("+back(w,L,off)+") ("+back(w,L,off+1)+")",call:name});
 const ng=(name,w,L,y,off=0)=>({name,type:wapp(y,off)+"+10*("+carr(w,off+1)+"+"+back(w,L,off)+")=2*"+wapp(w,off)+"+"+carr(w,off)+"+"+back(w,L,off+1),call:name});
 const gr=(name,w,L,y,off=0)=>({name,type:wapp(y,off)+"+10*("+carr(w,off+1)+"+"+back(w,L,off-1)+")="+wapp(w,off)+"+"+wapp(w,off-1)+"+"+carr(w,off)+"+"+back(w,L,off),call:name});
 const currentCols=()=>[col("hDI","d","N"),col("hUI","u","N"),col("hRI","r","N"),col("hQI","q","N"),col("hSI","s","(N+1)"),col("hVI","v","(N+1)")];
 const currentMaps=()=>[ng("hDMap","d","N","u"),ng("hUMap","u","N","r"),ng("hRMap","r","N","q"),gr("hQMap","q","N","s"),ng("hSMap","s","(N+1)","v")];
 const corridorCols=()=>[col("hFI","f","L"),col("hFNext","f","L",1),col("hAI","a","(L+1)"),col("hANext","a","(L+1)",1),col("hEI","e","(L+2)"),col("hENext","e","(L+2)",1)];
 const corridorMaps=()=>[gr("hFMap","f","L","a",1),gr("hAMap","a","(L+1)","e",1),gr("hEMap","e","(L+2)","d",1)];
 const configs=[
 {tail:"  have hDLowAfter",cols:[...currentCols(),col("hQPrev","q","N",-1),col("hSPrev","s","(N+1)",-1),col("hVPrev","v","(N+1)",-1)],maps:[...currentMaps(),ng("hSPrevMap","s","(N+1)","v",-1)],conditions:["hPrev","hDi","hLow","hBack","hGuardPrev","hResidue"],family:"future"},
 {tail:"  have hDSmall",cols:[col("hDI","d","N"),col("hUI","u","N"),col("hRI","r","N")],maps:[ng("hDMap","d","N","u"),ng("hUMap","u","N","r")],conditions:["hLow","hBack"],family:"simple"},
 {tail:"  have hEZero",cols:corridorCols(),maps:corridorMaps(),conditions:["hCurrent","hNextLow","hDBounds"],family:"corridor"},
 {tail:"  have hSLocal",cols:[...currentCols(),col("hQPreviousBounds","q","N",-1)],maps:currentMaps(),conditions:["hQPrev","hLow","hBack"],extra:[{name:"hBounds",type:originalDecls[1].result,call:"hBounds"}],family:"future"},
 {tail:"  have hSLocal",cols:[...currentCols(),col("hQPreviousBounds","q","N",-1)],maps:currentMaps(),conditions:["hLow","hBack","hMode","hResidue"],family:"future"},
 {tail:"  rcases hCurrent",cols:corridorCols(),maps:corridorMaps(),conditions:["hCurrent","hNextLow","hBack","hDBounds"],family:"corridor"},
 {tail:"  rcases hCurrent",cols:corridorCols(),maps:corridorMaps(),conditions:["hCurrent","hNextLow","hBack","hDBounds"],family:"corridor"}
 ];
 const exprs=[];
 for(const w of ["d","u","r","q","s","v","f","a","e"]){
  const L=["s","v"].includes(w)?"(N+1)":w==="a"?"(L+1)":w==="e"?"(L+2)":w==="f"?"L":"N";
  for(const off of [-1,0,1,2]){
   const tag=off===-1?"p":String(off);
   exprs.push({expression:wapp(w,off),variable:w+"_x"+tag});
   exprs.push({expression:carr(w,off),variable:w+"_l"+tag});
   exprs.push({expression:back(w,L,off),variable:w+"_r"+tag});
  }
 }
 // d is the unstructured output row in corridor declarations; its values use no width.
 const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const reFor=s=>new RegExp("\\b"+esc(s).replace(/\\ /g,"\\s*").replace(/ /g,"\\s*").replace(/\\\+/g,"\\s*\\+\\s*").replace(/-/g,"\\s*-\\s*")+"(?![A-Za-z0-9_])","g");
 const sorted=[...exprs].sort((a,b)=>b.expression.length-a.expression.length);
 const abstract=text=>{let out=text;for(const x of sorted)out=out.replace(reFor(x.expression),x.variable);return out;};
 const rows=[];
 for(let j=0;j<originalDecls.length;j++){
  const d=originalDecls[j],c=configs[j],tailOffset=d.proof.indexOf(c.tail);need(tailOffset>=0,"tail "+d.name);
  const tail=d.proof.slice(tailOffset).trimEnd()+"\n";
  let prefix=d.proof.slice(0,tailOffset);
  if(c.family==="future"){
    prefix=prefix.replace("  have hPred : i-1+1=i := by omega\n","  rcases scalar_future_indices N i hi hRoom with\n    ⟨hPrevN, hIN, hIS, hPrevS, hPred⟩\n");
    prefix=prefix.replace(/column_constraints ([durq]) N i (hd|hu|hr|hq) \(by omega\)/g,"column_constraints $1 N i $2 hIN");
    prefix=prefix.replace(/column_constraints ([sv]) \(N\+1\) i (hs|hv) \(by omega\)/g,"column_constraints $1 (N+1) i $2 hIS");
    prefix=prefix.replace(/column_constraints q N \(i-1\) hq \(by omega\)/g,"column_constraints q N (i-1) hq hPrevN");
    prefix=prefix.replace(/column_constraints ([sv]) \(N\+1\) \(i-1\) (hs|hv) \(by omega\)/g,"column_constraints $1 (N+1) (i-1) $2 hPrevS");
    prefix=prefix.replace(/nongrowing_balance ([dur]) N i (hd|hu|hr) \(by omega\)/g,"nongrowing_balance $1 N i $2 hIN");
    prefix=prefix.replace("growing_balance q N i hq hi (by omega)","growing_balance q N i hq hi hIN");
    prefix=prefix.replace("nongrowing_balance s (N+1) i hs (by omega)","nongrowing_balance s (N+1) i hs hIS");
    prefix=prefix.replace("nongrowing_balance s (N+1) (i-1) hs (by omega)","nongrowing_balance s (N+1) (i-1) hs hPrevS");
    prefix=prefix.replace(/h(DU|UR|RQ|QS) i \(by omega\)/g,"h$1 i hIN");
    prefix=prefix.replace("hSV i (by omega)","hSV i hIS").replace("hSV (i-1) (by omega)","hSV (i-1) hPrevS");
    if(j===3)prefix=prefix.replace("d u r N i hd hu hr (by omega) hDNG hUNG","d u r N i hd hu hr hIN hDNG hUNG").replace("(hUR i hIN) (by omega) (by omega)","(hUR i hIN) ⟨hLow.1, hLow.2.1⟩ ⟨hBack.1, hBack.2.1, hBack.2.2.1⟩");
  }
  if(c.family==="corridor"){
    prefix=prefix.replace("  have hPred : (i+1)-1=i := by omega\n","  rcases scalar_corridor_indices L i hRoom with\n    ⟨hIL, hNextL, hIA, hNextA, hIE, hNextE, hNextPos, hPred⟩\n");
    for(const [w,L,h,a,b] of [["f","L","hf","hIL","hNextL"],["a","(L+1)","ha","hIA","hNextA"],["e","(L+2)","he","hIE","hNextE"]]){
      prefix=prefix.replace("column_constraints "+w+" "+L+" i "+h+" (by omega)","column_constraints "+w+" "+L+" i "+h+" "+a);
      prefix=prefix.replace("column_constraints "+w+" "+L+" (i+1) "+h+" (by omega)","column_constraints "+w+" "+L+" (i+1) "+h+" "+b);
      prefix=prefix.replace("growing_balance "+w+" "+L+" (i+1) "+h+" (by omega) (by omega)","growing_balance "+w+" "+L+" (i+1) "+h+" hNextPos "+b);
    }
  }
  need(!/\bomega\b/.test(prefix),"no public prefix omega "+d.name);
  const hypotheses=[...c.cols,...c.maps,...c.conditions.map(name=>({name,type:d.binderMap[name],call:name})),...(c.extra||[])];
  need(hypotheses.every(x=>typeof x.type==="string"),"complete hypotheses");
  const htypes=hypotheses.map(h=>({...h,scalar_type:abstract(h.type)}));
  const result=abstract(d.result),body=abstract(tail);
  const combined=htypes.map(x=>x.scalar_type).join("\n")+"\n"+result+"\n"+body;
  need(!/\b(?:carry|backCarry|nextColumns|Admissible)\b/.test(combined),"pure scalar core "+d.name);
  const used=exprs.filter(x=>new RegExp("\\b"+x.variable+"\\b").test(combined));
  const vars=[...new Map(used.map(x=>[x.variable,x])).values()];
  const scalarName="scalar_"+d.name;
  const core="private theorem "+scalarName+"\n    ("+vars.map(x=>x.variable).join(" ")+" : Nat)\n"+
   htypes.map(h=>"    ("+h.name+" : "+h.scalar_type+")").join("\n")+" :\n    "+result+" := by\n"+
   "  unfold ScalarColumn at "+c.cols.map(x=>x.name).join(" ")+"\n"+body+"\n";
  const call="  exact "+scalarName+"\n    "+vars.map(x=>"("+x.expression+")").join(" ")+"\n    "+hypotheses.map(x=>x.call).join(" ")+"\n\n";
  rows.push({name:d.name,arity:d.arity,original_header:d.header,core,proof:"\n"+prefix.trimStart()+call,variables:vars,hypotheses:htypes,original_tail:tail,scalar_tail:body,tail_offset:tailOffset});
 }
 let current=original;const stages=[],bodies=new Map();
 function edit(label,before,after){need(current.split(before).length===2,"unique span "+label);const prev=current,pos=current.indexOf(before);current=current.slice(0,pos)+after+current.slice(pos+before.length);const a=id(prev),b=id(current);bodies.set(a.computed_git_blob,{record:a,body:prev});bodies.set(b.computed_git_blob,{record:b,body:current});stages.push({label,before_record:a,after_record:b,positions:[{start_utf16:pos,before_text:before,after_text:after}]});}
 edit("Replace shared bridge proof implementation with accepted scalar organization and pure index lemmas",original.slice(helperStart,firstPublic),helperNew);
 for(const row of rows){
   edit("Insert private pure Nat arithmetic core "+row.name,row.original_header,row.core+row.original_header);
   const d=originalDecls.find(x=>x.name===row.name);
   edit("Replace public arithmetic tail with exact scalar application "+row.name,d.header+":= by"+d.proof,d.header+":= by"+row.proof);
 }
 need([...current.matchAll(/^theorem /gm)].length===7,"public count");
 for(const d of originalDecls)need(current.includes(d.header+":= by"),"public header preserved "+d.name);
 return {source:current,record:id(current),source_before:{record:id(original),body:original},donor:{record:id(accepted),names:donorNames},rows,stages,source_pool:[...bodies.values()],qualification:"Source-only proof organization repair; no compiler, Lean, actual gate or accepted proof was invoked."};
}
