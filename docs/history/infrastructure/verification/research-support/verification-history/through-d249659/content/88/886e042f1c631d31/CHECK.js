function peerNeutralRange(I,get){
const C=[],c=(name,v)=>C.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),flat=x=>x.replace(/\s+/g,""),body=(s,n)=>get(s,n).split(":=").slice(1).join(":=").trim();
const r=I.rank,a=I.actual,d=JSON.parse(I.data),old=JSON.parse(I.oldData),rp=JSON.parse(I.rankPlan),ap=JSON.parse(I.actualPlan),orp=JSON.parse(I.oldRankPlan),oap=JSON.parse(I.oldActualPlan),oldN=new Map(old.nodes.map(n=>[n.word.join(),n])),N=new Map(d.nodes.map(n=>[n.word.join(),n]));
c("exact original private macro supplier",r.includes("let supplier := \`P196.Direct196Overflow.BNeutralSevenBackwardCertificate")&&r.includes("let space := \`Direct196Overflow.BNeutralSevenBackwardCertificate")&&r.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
c("only three original private symbols reused",eq([...r.matchAll(/reuseNeutral31\[(\w+)\]/g)].map(x=>x[1]).sort(),["certificate","checked_rows","filtered_complete"]));
c("certificate and CheckedRows original aliases",body(r,"originalCertificate")==="reuseNeutral31[certificate]"&&body(r,"originalCheckedRows")==="reuseNeutral31[checked_rows]");
c("lookup preservation separate finite decide",get(r,"originalLookupsPreserved").includes("originalCertificate.All (fun w r => lookup certificate w=some r)")&&flat(body(r,"originalLookupsPreserved"))==="bydecide");
const tr=get(r,"transferred_original_row");
c("old complete rows give original successor rank",tr.includes("checkedRows_closed originalCheckedRows foundOriginal member"));
c("successor lookup transported through original All",tr.includes("lookup_all originalLookupsPreserved found")&&tr.includes("simpa only [checkBelow,foundHere,decide_eq_true_eq] using smaller"));
c("original APIs provide these exact implications",I.cert.includes("checkRow_sound (lookup_all checked hp) hq")&&I.cert.includes("theorem lookup_all"));
const expr=body(r,"certificate"),tok=expr.match(/\.node|\.empty|[0-9]+|[()[\],]/g)||[];let pos=0;const all=[];
function eat(x){const v=tok[pos++];if(x!==undefined&&x!==v)throw Error("tree token");return v;}
function parse(){if(tok[pos]==="("){eat("(");const v=parse();eat(")");return v;}if(tok[pos]===".empty"){eat();return null;}eat(".node");const key=Number(eat());eat("[");const word=[];while(tok[pos]!=="]"){word.push(Number(eat()));if(tok[pos]===",")eat(",");else break;}eat("]");const rank=Number(eat()),left=parse(),right=parse(),v={key,word,rank,left,right};all.push(v);return v;}
const tree=parse(),ids=[...r.matchAll(/^private theorem checked_row_(\d+)\s*:/gm)].map(x=>Number(x[1])),rows=new Map();let reused=0,fresh=0;
c("123 exact tree nodes and names",pos===tok.length&&all.length===123&&ids.length===123&&new Set(ids).size===123);
for(const id of ids){const st=get(r,"checked_row_"+id),m=/checkRow certificate filteredPredecessors (\[[\d,\s]+\]) (\d+)=true/.exec(st),word=JSON.parse(m[1]),rank=Number(m[2]),o=oldN.get(word.join()),proof=flat(body(r,"checked_row_"+id));rows.set(word.join(),{id,rank});if(o){reused++;c("transferred row "+word.join(),rank===o.rank&&proof==="transferred_original_row__(bydecide)");}else{fresh++;c("new complete inverse row "+word.join(),proof==="bydecide");}}
c("31 reused and92 new inverse rows",reused===31&&fresh===92);
c("all full words ranks and keys match frozen data",all.every(n=>n.word.length===7&&n.word.every(x=>0<=x&&x<=18)&&n.key===n.word.reduce((x,y)=>19*x+y,1)&&N.get(n.word.join())?.rank===n.rank&&rows.get(n.word.join())?.rank===n.rank));
function lookup(t,w){if(!t)return null;const k=w.reduce((x,y)=>19*x+y,1);if(k<t.key)return lookup(t.left,w);if(k>t.key)return lookup(t.right,w);return eq(w,t.word)?t.rank:null;}
c("31 original lookups preserved",old.nodes.every(n=>lookup(tree,n.word)===n.rank));
const proof=n=>n?"⟨"+proof(n.left)+",checked_row_"+rows.get(n.word.join()).id+","+proof(n.right)+"⟩":"True.intro";
c("CheckedRows proof follows exact123-node All structure",flat(body(r,"checked_rows"))===flat("by exact "+proof(tree)));
const seeds=old.seeds.flatMap(w=>Array.from({length:6},(_,j)=>w.slice(0,6).concat(9+j)));
c("range definition covers all36 full seeds",flat(body(r,"neutralSevenRangeSeeds"))===flat("neutralSevenSeeds.flatMap (fun w => (List.range 6).map (fun j => w.take 6 ++ [9+j]))")&&new Set(seeds.map(w=>w.join())).size===36&&seeds.every(w=>lookup(tree,w)!==null&&lookup(tree,w)<=3));
c("range membership uses old bit lemma and exact v-9 witness",r.includes("neutral_seven_seed_mem p a r pBit aBit rBit cap")&&r.includes("refine ⟨v-9,List.mem_range.mpr (by omega),?_⟩")&&r.includes("have same : 9+(v-9)=v := by omega"));
c("all36 initial lookups checked",get(r,"initial_checked").includes("neutralSevenRangeSeeds.all (checkInitial certificate 3)=true")&&flat(body(r,"initial_checked"))==="bydecide");
c("rank bound reuses original complete path theorem",flat(r).includes(flat("initial_backPath_length_le checked_rows reuseNeutral31[filtered_complete] path initial")));
const bad=JSON.parse(body(I.oldBad,"FixedZeroAbsentHeads"));let edges=0,blocked=0,valid=true;const bh=new Set();
for(const n of d.nodes){if(!eq(n.all.filter(w=>!bad.some(b=>eq(b,w.slice(0,3)))),n.edges))valid=false;edges+=n.edges.length;blocked+=n.blocked.length;n.blocked.forEach(w=>bh.add(w.slice(0,3).join()));for(const w of n.edges)if(!N.has(w.join())||N.get(w.join()).rank>=n.rank)valid=false;}
c("same old11 closes123 nodes127 edges5 blocked",valid&&N.size===123&&edges===127&&blocked===5&&eq([...bh],["2,13,14"])&&d.closed===true&&d.frontier.length===0);
const seen=new Set();function walk(w){if(seen.has(w.join()))return;seen.add(w.join());N.get(w.join()).edges.forEach(walk);}seeds.forEach(walk);
c("36-root certificate reaches all123",seen.size===123);
c("original new30 exploration distinct from whole36",d.seeds.length===30&&d.seeds.every(w=>w[6]!==11)&&d.reachable_words.length===117&&[...N.keys()].filter(k=>!oldN.has(k)).length===92);
c("same actual row gives original lateness",a.includes("actual_ten_nonfourteen_third_late t n d can outer thirdNotFourteen")&&a.includes("columnSum d n 2=1+9*a"));
c("all-clock range contract no later current premise",a.includes("(cap : p+a≤1) (lower : 9≤v) (upper : v≤14)")&&!a.includes("currentDigits")&&a.includes("neutral_seven_range_seed_mem p a r v pBit aBit rBit cap lower upper"));
c("same actual four-step path and old11 cap",flat(a).includes(flat("actual_excluded_prefix_path FixedZeroAbsentHeads actual_fixed_zero_head_impossible 7 (by decide) 4 t n d can (by omega) (by omega)")));
c("same edge and contradiction to rank3",a.includes("have samePath : BackPath FilteredEdge 4 (wordPrefix (columnSum d n) 7) z := path")&&a.includes("have bound := neutral_seven_range_backward_path_bound member samePath\n  omega"));
for(const[s,f,i,pl,q,k,n,e]of [[r,I.rankFull,I.rankImported,rp,3,2,31,49],[a,I.actualFull,I.actualImported,ap,1,1,90,157]]){
const t=pl.targets[0],pub=t.contracts.filter(x=>x.kind==="theorem");
c(t.module+" stage query contract",(s.match(/^#print axioms/gm)||[]).length===q&&(f.match(/^#print axioms/gm)||[]).length===k&&(i.match(/^#print axioms/gm)||[]).length===k&&eq(t.source_stage_query_contract,[q,0,k,k]));
for(const z of pub){const name=z.name.split(".").pop(),decl=get(s,name),h=decl.slice(("theorem "+name).length,decl.indexOf(":="));c("full typed audit "+name,flat(h)===flat(z.header)&&flat(f).includes(flat("example "+h+" := "+z.name+" "+z.arguments)));}
c(t.module+" imported queries",eq(i.match(/^#print axioms .*$/gm),pub.map(x=>"#print axioms "+x.name)));
c(t.module+" no proof escape or native object",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)&&t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
const rows={...pl.providers,...pl.pending_providers,...Object.fromEntries(pl.targets.map(x=>[x.module,x]))},std=new Set(["Lean","Std"]),proj=x=>x.filter(z=>!std.has(z)),keys=Object.keys(rows),ord=new Map(pl.topological_order.map((x,j)=>[x,j]));
c("plan"+n+" full acyclic project graph",keys.length===n&&Object.keys(pl.graph).length===n&&ord.size===n&&keys.every(x=>eq(proj(pl.graph[x]),proj(rows[x].imports))&&proj(pl.graph[x]).every(z=>ord.has(z)&&ord.get(z)<ord.get(x))));
const hit=new Set(),visit=x=>{if(std.has(x)||hit.has(x))return;hit.add(x);pl.graph[x].forEach(visit);};visit(t.module);
c("plan"+n+" exact counts and reachability",pl.node_count===n&&pl.project_import_edges===e&&keys.reduce((z,x)=>z+proj(pl.graph[x]).length,0)===e&&hit.size===n&&pl.reachable_node_count===n);
}
c("range definition equality audited",flat(I.rankFull).includes(flat("neutralSevenRangeSeeds = "+body(r,"neutralSevenRangeSeeds")+" := rfl")));
c("old31 target literal dependency",eq(rp.pending_providers[orp.targets[0].module],orp.targets[0]));
c("original27 and84 providers unchanged",eq(rp.providers,orp.providers)&&eq(ap.providers,oap.providers));
c("range rank literal actual dependency",eq(ap.pending_providers[rp.targets[0].module],rp.targets[0]));
c("no old actual cap or later-cell dependency",!Object.keys(ap.pending_providers).some(x=>/NonNine|Eighth|Ninth|BNeutralSevenActualExclusion$/.test(x)));
return{schema:"p196-neutral-range-delta-distinct-peer-result-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,old_rows_transferred:reused,new_inverse_rows:fresh,certificate_nodes:all.length,whole_range_roots:seeds.length,whole_range_reachable:seen.size,edges,blocked,native_invocations:0,accepted_provider_replays:0,cached_inverse_recomputations:0,inverse_graph_recomputations:0,original_orbit_recomputations:0};
}