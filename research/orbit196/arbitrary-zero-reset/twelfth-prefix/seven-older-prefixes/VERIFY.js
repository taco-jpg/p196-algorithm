return function verify(packet) {
 const records=[],ck=(group,name,pass,details=null)=>{records.push({group,name,pass:!!pass,details});if(!pass)throw Error(group+": "+name);};
 const byPath=new Map();for(const f of packet.files){if(byPath.has(f.path))throw Error("duplicate path");byPath.set(f.path,f);}
 const get=p=>{const f=byPath.get(p);if(!f)throw Error("missing "+p);return f.content;};
 const H=Function(get("tools/identity.js"))();
 const P=Function(get("tools/lean_header_parser.js")+";return {hparse,tok,stripComments};")();
 for(const f of packet.files){if(f.path==="seven-prefix/CHECK_OUTPUT.json")continue;const id=H.ident(f.content);ck("identity",f.path,id.bytes===f.bytes&&id.sha256===f.sha256&&id.git_blob===f.git_blob);}
 const scope=JSON.parse(get("seven-prefix/SCOPE.json"));
 ck("scope","source-only and unchanged authority",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_calls===0&&scope.new_original17_premises===0&&scope.new_predecessor_selectors===0&&scope.whole_branch_closures===0);
 const nodes=packet.files.filter(f=>f.module&&f.path.startsWith("sources/")),modules=new Map(nodes.map(f=>[f.module,f]));
 const graph=JSON.parse(get("seven-prefix/SELECTED_SOURCE_GRAPH.json"));
 ck("graph","245 exact sources",nodes.length===245&&modules.size===245&&graph.nodes.length===245);
 let edges=0;const imports=new Map();
 for(const f of nodes){
  const a=[...f.content.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),g=graph.nodes.find(x=>x.module===f.module);
  ck("graph","node:"+f.module,!!g&&g.git_blob===f.git_blob&&JSON.stringify(g.imports)===JSON.stringify(a));
  const p=a.filter(x=>x.startsWith("P196."));imports.set(f.module,p);
  for(const m of p){edges++;ck("imports",f.module+"->"+m,modules.has(m));}
 }
 ck("graph","410 imports",edges===410&&graph.edges===410);
 const active=new Set(),visited=new Set();function visit(m){if(active.has(m))throw Error("cycle "+m);if(visited.has(m))return;active.add(m);for(const n of imports.get(m))visit(n);active.delete(m);visited.add(m);}
 visit(graph.root);ck("graph","whole source closure",visited.size===245);
 const sources=[get("sources/P196/Direct196Overflow/AZeroTwelfthSevenOlderPrefixes.lean"),get("sources/P196/Direct196Overflow/AZeroTwelfthSevenPrefixHistory.lean")];
 const audits=[get("audits/AZeroTwelfthSevenOlderPrefixesFull.lean"),get("audits/AZeroTwelfthSevenPrefixHistoryFull.lean")];
 const names=["supplied_twelfth_four_prefixes","supplied_seven_older_prefixes","bounded_seventh_seven_prefixes","supplied_first_hit_A0_seven_older_prefixes"],arities=[14,19,7,17];
 const interfaces=JSON.parse(get("seven-prefix/INTERFACES.json"));
 const examples=audits.map(s=>{const starts=[...s.matchAll(/^example\b/gm)].map(x=>x.index);return starts.map((a,i)=>s.slice(a,Math.min(starts[i+1]??s.length,s.indexOf("#print axioms",a)<0?s.length:s.indexOf("#print axioms",a))));});
 ck("API","eight full examples",examples[0].length===4&&examples[1].length===4);
 let primary=0,supplemental=0;
 for(let i=0;i<4;i++){
  const si=i<2?0:1,ei=i%2,h=P.hparse(sources[si],names[i]),example=examples[si][ei],cut=example.indexOf(":="),a=P.hparse(example.slice(0,cut).replace(/^example/,"theorem _audit")+" := by trivial","_audit");
  ck("API",names[i]+":arity",h.args.length===arities[i]);primary+=h.args.length;
  ck("API",names[i]+":binders",JSON.stringify(h.groups)===JSON.stringify(a.groups));
  ck("API",names[i]+":full conclusion",JSON.stringify(h.result)===JSON.stringify(a.result));
  ck("API",names[i]+":full call",JSON.stringify(P.tok(example.slice(cut+2)))===JSON.stringify([names[i],...h.args]));
  ck("API",names[i]+":interface",JSON.stringify(h.header)===JSON.stringify(interfaces[i].header)&&JSON.stringify(h.result)===JSON.stringify(interfaces[i].conclusion));
  ck("API",names[i]+":axiom query",sources[si].includes("#print axioms "+names[i])&&audits[si].includes("#print axioms "+names[i]));
 }
 for(const [si,ei,ti,projection] of [[0,2,0,".1"],[0,3,1,".2.2.1"],[1,2,3,".1"],[1,3,3,".1.1"]]){
  const h=P.hparse(sources[si],names[ti]),example=examples[si][ei],cut=example.indexOf(":="),a=P.hparse(example.slice(0,cut).replace(/^example/,"theorem _audit")+" := by trivial","_audit");
  ck("retention",si+":"+ei+":all binders",JSON.stringify(h.groups)===JSON.stringify(a.groups));
  ck("retention",si+":"+ei+":projection",JSON.stringify(P.tok(example.slice(cut+2)))===JSON.stringify(P.tok("("+names[ti]+" "+h.args.join(" ")+")"+projection)));
  supplemental+=a.args.length;
 }
 ck("API","124 full arguments",primary===57&&supplemental===67&&scope.total_audit_arguments===124);
 const previous=P.hparse(get("sources/P196/Direct196Overflow/AZeroTwelfthEarlierPrefixHistory.lean"),"supplied_first_hit_A0_earlier_pairs"),current=P.hparse(sources[1],names[3]);
 ck("retention","original17 binder groups literal",JSON.stringify(previous.groups)===JSON.stringify(current.groups));
 ck("retention","whole prior result first",JSON.stringify(current.result.slice(0,previous.result.length+3))===JSON.stringify(["(",...previous.result,")","∧"]));
 for(const [i,s] of sources.entries()){
  ck("source","strict options:"+i,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  ck("source","no holes:"+i,!/\b(sorry|admit|axiom)\b/.test(P.stripComments(s)));
  ck("source","no new row selector:"+i,!/actual_previous_rows|actual_twelfth_from_eleventh|Classical\.choose/.test(s));
 }
 const triples=JSON.parse(get("seven-prefix/TRIPLES.json")),ll=w=>"["+w.join(",")+"]";
 ck("triples","seven distinct complete triples",triples.length===7&&new Set(triples.map(JSON.stringify)).size===7&&triples.every(t=>t.length===3&&t.every(w=>w.length===4)));
 const literal="["+triples.map(t=>"("+t.map(ll).join(",")+")").join(",")+"]";
 const definition=sources[0].slice(sources[0].indexOf("def sevenOlderPrefixes"),sources[0].indexOf("theorem supplied_twelfth_four_prefixes"));
 ck("triples","exact defined list",JSON.stringify(P.tok(definition.slice(definition.indexOf(":=")+2)))===JSON.stringify(P.tok(literal)));
 const classifiers=get("sources/P196/Direct196Overflow/AZeroTwelfthEarlierPrefixCases.lean"),cn=["earlier_pairs_2417","earlier_pairs_277_nine","earlier_pairs_277_twelve"],targets=[[2,4,17,14],[2,7,7,9],[2,7,7,12]];
 for(let i=0;i<3;i++){
  const pairs=triples.filter(t=>JSON.stringify(t[0])===JSON.stringify(targets[i]));
  const expected="earlierPairs "+ll(targets[i])+" = ["+pairs.map(t=>"("+ll(t[1])+","+ll(t[2])+")").join(",")+"]";
  ck("triples","exact earlier correlation:"+i,JSON.stringify(P.hparse(classifiers,cn[i]).result)===JSON.stringify(P.tok(expected)));
 }
 ck("source","existing same-row nongrowing consumer",sources[0].includes("twelfth_front_nongrowing s J v p r z u a b U V W hT"));
 ck("source","growing alternative contradiction uses both actual carries",sources[0].includes("have hZero := hNG.2.1")&&sources[0].includes("have hOne := hGrow.2.1"));
 ck("source","both nongrowing fourth-column cases retained",sources[0].includes("(hCases.1 hB2).1")&&sources[0].includes("rcases hCases.2 hB2 with hNine | hTwelve"));
 ck("source","both predecessor components projected",sources[0].split("congrArg Prod.fst").length-1===7&&sources[0].split("congrArg Prod.snd").length-1===7);
 const bindings=JSON.parse(get("seven-prefix/SAME_WITNESS_BINDINGS.json"));
 ck("witness","existing tuple destructured once",sources[1].includes("obtain ⟨"+bindings.selected_pattern.join(",")+"⟩ := hN"));
 ck("witness","original tuple length unchanged",bindings.selected_pattern.length===bindings.original_pattern.length);
 ck("witness","same existing rows and joins",sources[1].includes("t (L - 2) v6 p r z a10 a11 a12 K10 K11 K12 C D c d'")&&sources[1].includes("hTwelfth hCases hF"));
 ck("witness","age from original ht and hpal",sources[1].includes("supplied_earlier_forward t K12 a12 C D c d' ht hpal hRows"));
 ck("witness","whole retained parent first",sources[1].includes("have hKeep := hN")&&sources[1].includes("exact ⟨hKeep,p,r,z,a10,a11,a12,K10,K11,K12,c,C,d',D,hNew⟩"));
 ck("witness","original17 applies exact helper",sources[1].includes("(bounded_seventh_seven_prefixes t L v6 w hN ht hpal).2"));
 const pin=JSON.parse(get("seven-prefix/GENERIC_SOURCE_PIN.json"));
 ck("native boundary","exact accepted generic source only",modules.get("P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay").git_blob===pin.source.git_blob&&pin.source.git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&pin.root365_native_calls===0);
 ck("native boundary","pending exact consumer",modules.get("P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion").git_blob==="83c8c006dca051780069838832fac7f66665802c");
 const initial=get("seven-prefix/history/RAW_AUDIT_INITIAL.lean"),correction=JSON.parse(get("seven-prefix/history/AUDIT_CORRECTION.json"));
 ck("history","initial raw audit retained",H.ident(initial).git_blob===correction.original.git_blob);
 ck("history","only stray end removed",initial.endsWith("\nend\n")&&initial.slice(0,-4)===audits[0]&&H.ident(audits[0]).git_blob===correction.selected.git_blob&&correction.native_calls===0);
 const ns=JSON.parse(get("seven-prefix/HISTORY_AUDIT_NAMESPACE_CORRECTION.json"));
 for(let i=0;i<ns.affected.length;i++){
  const c=ns.affected[i],old=get("seven-prefix/history/HISTORY_AUDIT_NAMESPACE_INITIAL_"+i+".lean"),now=get(c.path);
  ck("namespace","both exact versions:"+i,H.ident(old).git_blob===c.original.git_blob&&H.ident(now).git_blob===c.selected.git_blob);
  ck("namespace","only root namespace line added:"+i,old.replace("\nopen AZeroNongrowingInverseCore","\nopen Direct196Overflow\nopen AZeroNongrowingInverseCore")===now);
  ck("namespace","root visible before short opens:"+i,now.indexOf("\nopen Direct196Overflow\n")>=0&&now.indexOf("\nopen Direct196Overflow\n")<now.indexOf("\nopen AZero"));
 }
 ck("namespace","no theorem source altered",ns.changed_theorem_source_bodies===0&&ns.changed_examples_applications_queries===0&&ns.native_calls===0);
 return {schema:"P196_SEVEN_PREFIX_SOURCE_DATA_CHECK_V1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:records.length,groups:new Set(records.map(x=>x.group)).size,failed:[],source_nodes:245,source_edges:410,public_arities:arities,total_audit_arguments:124,audit_examples:8,seven_correlated_triples:triples,native_calls:0,records};
}