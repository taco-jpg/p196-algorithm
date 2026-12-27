return function reviewDualCuts(I){
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {declaration,compact};")();
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>w.join(","),c=P.compact;
 function ck(name,pass,evidence){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name+" "+JSON.stringify(evidence));}
 function decl(s,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error(name);const t=s.slice(m.index),z=/\n(?:private (?:theorem|def)|theorem |def |#print|end )/.exec(t.slice(1));return(z?t.slice(0,z.index+1):t).trim();}
 const source=I.source,audit=I.audit,data=JSON.parse(I.handoff_raw).output;
 for(const [name,body,pin]of [["source",source,I.pins.source],["audit",audit,I.pins.audit],["small6",I.small6_source,I.pins.small6],["accepted5",I.accepted_five,I.pins.accepted_five],["certificate",I.certificate_source,I.pins.certificate],["inverse",I.inverse_source,I.pins.inverse],["DATA",I.handoff_raw,I.pins.handoff]])
  ck(name+" exact full body",eq(H.textPin(body),pin),pin);
 ck("one accepted import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]),true);
 ck("no unsafe or placeholder source",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")),true);
 for(const n of["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"])ck("literal reviewed helper "+n,decl(source,n)===decl(I.small6_source,n),H.textPin(decl(source,n)));
 ck("accepted five theorem reused directly",source.includes("EarlierFiveAncestryCuts.numeric_time_le_rank")&&!/theorem\s+numeric_five_time_le_rank/.test(source)&&decl(I.accepted_five,"numeric_time_le_rank").includes("t ≤ r"),true);
 const ep=P.declaration(source,"theorem numeric_after_eleven_excludes"),ex=P.declaration(audit,"example");
 ck("full8 public domains",ep.args.length===8&&c(ep.groups.join(""))===c("(n t : Nat) (hn : 0 < n) (ht : 11 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)"),ep.args);
 ck("same full8 audit domains",eq(ep.groups,ex.groups),true);
 ck("complete public proof preserved",c(decl(source,"numeric_after_eleven_excludes"))===c(I.expected_endpoint_proof),true);
 const ca=(a,b)=>Math.floor((a+b)/10),di=(a,b)=>(a+b)%10;
 function inverse(p){
  let states=[{w:[],lo:0,hi:0}];
  for(const v of p){const next=[];for(const s of states)for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(ca(a,z)===s.hi&&di(a,s.lo)+di(a,z)===v)next.push({w:[...s.w,a],lo:ca(a,s.lo),hi:z});states=next;}
  const out=states.filter(s=>(s.w[0]??0)>0).map(s=>s.w);
  if(p.length&&p[0]>0&&p[0]<=10){
   const a=p[0]<=9?p[0]+9:9;states=[{w:[a],lo:ca(a,0),hi:1}];
   for(const v of p.slice(1)){const next=[];for(const s of states)for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(ca(s.w.at(-1),z)===s.hi&&di(a,s.lo)+di(s.w.at(-1),z)===v)next.push({w:[...s.w,a],lo:ca(a,s.lo),hi:z});states=next;}
   for(const s of states)if([0,1].some(z=>ca(s.w.at(-1),z)===s.hi))out.push(s.w);
  }return out;
 }
 const recursive=new Function(I.inverse_program)();
 function parse(s){const raw=s.slice(s.indexOf(":=")+2).trim(),ts=raw.match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g)||[];if(ts.join("")!==c(raw))throw Error("Tree token");let i=0;function t(x){if(ts[i++]!==x)throw Error("Token "+x);}function go(){if(ts[i]==="RankTree.empty"){i++;return null;}t("(");t("RankTree.node");const pivot=Number(ts[i++]);t("[");const word=[];while(ts[i]!=="]"){word.push(Number(ts[i++]));if(ts[i]===",")i++;else if(ts[i]!=="]")throw Error("Word");}t("]");const rank=Number(ts[i++]),left=go(),right=go();t(")");return{pivot,word,rank,left,right};}const root=go();if(i!==ts.length)throw Error("Trailing tree");return root;}
 const code=w=>w.reduce((a,d)=>19*a+d,1);
 function look(t,w){const k=code(w);while(t){if(k<t.pivot)t=t.left;else if(t.pivot<k)t=t.right;else return eq(w,t.word)?t.rank:null;}return null;}
 function flat(t){return t?[...flat(t.left),t,...flat(t.right)]:[];}
 const graphs={};
 for(const [label,n,N,E,R,B,held]of[["six",6,219,193,55,5,data.six_rank_certificate],["five",5,242,275,4,10,data.five_rank_certificate]]){
  const tree=parse(decl(source,label+"RankTree")),nodes=flat(tree),rd=decl(source,label+"CutRoots"),roots=JSON.parse(rd.slice(rd.indexOf(":=")+2).trim()),old=new Map(held.nodes.map(x=>[key(x.word),x]));
  ck(label+" literal nodes complete",nodes.length===N&&new Set(nodes.map(x=>key(x.word))).size===N&&new Set(nodes.map(x=>x.pivot)).size===N,{nodes:N});
  ck(label+" exact public root list",roots.length===R&&eq(roots,held.roots.map(x=>x.word)),{roots:R});
  const re=new RegExp("private theorem ("+label+"_row_\\d+)\\s*:\\s*checkRow "+label+"RankTree SevenColumn\\.prefixPredecessors (\\[[\\d,\\s]+\\]) (\\d+) = true := by\\s*decide","g"),ms=[...source.matchAll(re)],rm=new Map(ms.map(m=>[key(JSON.parse(m[2])),{name:m[1],rank:Number(m[3])}]));
  ck(label+" ordinary decide row count",ms.length===N&&rm.size===N,true);
  let edges=0;
  for(const r of nodes){const w=r.word,o=old.get(key(w)),p=inverse(w),p2=recursive.prefixPredecessors(w),bound=n===6?(w[0]!==w[5]||w[1]!==w[4]||w[2]!==w[3]):((w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]));
   ck(label+" exact tree row "+key(w),w.length===n&&w.every(d=>Number.isInteger(d)&&0<=d&&d<19)&&r.pivot===code(w)&&look(tree,w)===r.rank&&rm.get(key(w))?.rank===r.rank&&o?.rank===r.rank,{pivot:r.pivot,rank:r.rank});
   ck(label+" complete inverse "+key(w),eq(p,p2)&&eq(p,o?.predecessors)&&p.every(q=>look(tree,q)!==null&&look(tree,q)<r.rank),{predecessors:p,rank:r.rank});
   ck(label+" short-width obstruction "+key(w),bound,true);
   ck(label+" exact minimal rank "+key(w),r.rank===(p.length?1+Math.max(...p.map(q=>look(tree,q))):0),{rank:r.rank});edges+=p.length;
  }
  ck(label+" edge count",edges===E,{edges});
  for(const w of roots)ck(label+" root bound "+key(w),look(tree,w)!==null&&look(tree,w)<=B,{rank:look(tree,w),bound:B});
  function shape(t){return t?"⟨"+shape(t.left)+","+rm.get(key(t.word)).name+","+shape(t.right)+"⟩":"True.intro";}
  ck(label+" exact proof assembly",c(decl(source,label+"_checked_rows"))===c("private theorem "+label+"_checked_rows : CheckedRows "+label+"RankTree SevenColumn.prefixPredecessors := by unfold CheckedRows "+label+"RankTree exact "+shape(tree)),{rows:N});
  const wd="private theorem "+label+"_checked_widths : "+label+"RankTree.All (fun w _r => w.length = "+n+" ∧ "+(n===6?"sixWidthConflict":"EarlierFiveAncestryCuts.shortWidthConflict")+" w = true) := by decide";
  ck(label+" all-node width statement",c(decl(source,label+"_checked_widths"))===c(wd),true);
  ck(label+" all-root initial statement",c(decl(source,label+"_checked_initials"))===c("private theorem "+label+"_checked_initials : "+label+"CutRoots.all (checkInitial "+label+"RankTree "+B+") = true := by decide"),true);
  graphs[label]={nodes:N,edges,roots:R,maxrank:Math.max(...nodes.map(x=>x.rank)),rootWords:roots};
 }
 const expanded=ep.result.replaceAll("sixCutRoots",JSON.stringify(graphs.six.rootWords)).replaceAll("fiveCutRoots",JSON.stringify(graphs.five.rootWords));
 ck("literal full audit with all59 roots",c(expanded)===c(ex.result),true);
 ck("exact full8 application and axiom audit",c(audit).includes("numeric_after_eleven_excludesnthnhtdLhdhL")&&audit.includes("#print axioms P196.Direct196Nongrowth.OlderThirdFourNongrowthHistoryCuts.numeric_after_eleven_excludes"),true);
 ck("exactly one public theorem",(source.match(/^theorem /gm)||[]).length===1,true);
 ck("time bound excludes both rank maxima",11>graphs.six.maxrank&&11>graphs.five.maxrank,{time:11,bounds:[5,10]});
 const findings=[
 "Both literal RankTrees were parsed independently, including every pivot, word, rank and two children.",
 "Exact whole-word lookup follows the accepted API; no sortedness or code injectivity assumption is substituted.",
 "The six graph has219 nodes,193 complete edges,55 roots and maximal rank5.",
 "The five graph has242 nodes,275 complete edges,4 roots and maximal rank10.",
 "An independently written iterative carry enumerator agrees on every row with the pinned recursive accepted-inverse port.",
 "Every complete incoming edge remains inside its certificate and strictly decreases rank.",
 "Every rank equals the minimal finite rank computed from the complete incoming set.",
 "Every six row excludes width6; every five row meets the accepted width5/6 obstruction predicate.",
 "Each ordinary decide row matches its literal tree node, and both recursive proof assemblies are reconstructed exactly.",
 "Both all-node width guards and all-root rank checks have their intended complete statements.",
 "The three private six helpers are literal copies from the independently reviewed168+26 small6 source.",
 "The accepted five numeric_time_le_rank theorem is reused directly without reproof or native execution.",
 "The full8 interface retains positive initial value, exact canonical orbit, width>=6 and time>=11.",
 "The same canonical row is excluded from both fixed root lists; no replacement witness appears in the endpoint.",
 "The imported audit explicitly enumerates all59 roots and applies the actual full8 declaration.",
 "This source/DATA review performs no Lean compile, object replay, original-provider request or ref mutation.",
 "Accepted31 native receipts and prior helper reviews are reused without rerun.",
 "The28 surviving W/X pairs are not claimed impossible, realizable or cyclic.",
 "P196 remains undecided; new source and copied six transport require genuine Lean admission."];
 return{schema:"p196-four-ng-dual-cuts-independent-review-v1",status:"PASS_SOURCE_DATA_ONLY_UNCOMPILED",passed:checks.length,failed:0,findings,checks,source:H.textPin(source),audit:H.textPin(audit),graphs,reused:I.reused,native:0,host:0,provider_original:0};
};