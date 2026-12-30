function check(I){
 const F=I.files,H=new Function(F['hash_integrity.js'])(),rows=[];
 const need=(name,x,detail)=>rows.push({check:name,passed:!!x,...(detail===undefined?{}:{detail})});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const compact=s=>s.replace(/\s+/g,'');
 const P=JSON.parse(F['dependency_plan.json']),O=JSON.parse(F['reference/accepted153_origin_plan.json']),C=JSON.parse(F['public_contracts.json']),AP=JSON.parse(F['consulted_apis.json']),A=JSON.parse(F['author_assessments.json']);
 const mod='P196.Direct196Overflow.BFifteenThreeTwoSevenReturn',T=P.targets[mod],s=F['BFifteenThreeTwoSevenReturn.lean'],u=F['BFifteenThreeTwoSevenReturn.full2_pred2.audit.lean'];
 for(const[n,p]of Object.entries(I.identities))need('Whole source-packet text identity '+n,H.utf8(F[n]).length===p.bytes&&H.sha256(F[n])===p.sha256);
 for(const[n,p]of Object.entries(I.selected_pins)){need('Selected published identity '+n,H.utf8(F[n]).length===p.bytes&&H.sha256(F[n])===p.sha256);}
 need('Full two-theorem two-predicate scope',T.full_theorem_count===2&&T.predicate_count===2&&Object.keys(C.theorems).length===2&&Object.keys(C.predicates).length===2&&Object.keys(P.targets).length===1);
 const th=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>C.namespace+'.'+x[1]),defs=[...s.matchAll(/^def (\w+)/gm)].map(x=>C.namespace+'.'+x[1]);
 need('Exact complete public inventories',eq(th,T.theorem_endpoints)&&eq(defs,T.definition_endpoints));
 for(const[n,h]of Object.entries(C.theorems)){
  need('Complete public theorem header '+n,s.includes(h+' := by'));
  need('Canonical/head-only entry '+n,(h.match(/\(can\s*:/g)||[]).length===1&&(h.match(/\(head\s*:/g)||[]).length===1&&!/\((?:room|clock|width|positive|age|early)\s*:/.test(h));
  const tail=h.replace('theorem '+n,'example');
  need('Complete theorem caller audit '+n,compact(u).includes(compact(tail+':=')));
 }
 for(const[n,definition]of Object.entries(C.predicates)){
  const rhs=definition.slice(definition.indexOf(':=')+2).trim();
  need('Complete predicate source '+n,s.includes(definition));
  need('Expanded predicate rfl audit '+n,compact(u).includes(compact(n+' t n d = ('+rhs+') := rfl')));
  need('Full predicate signature audit '+n,compact(u).includes(compact('#check ('+n+' : Nat → Nat → (Nat → Nat) → Prop)')));
 }
 need('Four axiom endpoints and identical order',eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[...T.theorem_endpoints,...T.definition_endpoints])&&eq([...u.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[...T.theorem_endpoints,...T.definition_endpoints]));
 need('Audit complete two caller plus two body examples',(u.match(/^example\b/gm)||[]).length===4&&(u.match(/^#check\b/gm)||[]).length===2);
 need('No admissions, native decisions, bare prefix binder or unavailable by_contra',!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(s)&&!/\bprefix\b/.test(s));
 need('Official private-name reference without copied helper declarations',s.includes('Lean.mkPrivateNameCore supplier (space ++ n.getId)')&&!/^private (?:theorem|def)\b/m.test(s));
 const aliasNames=[...new Set([...s.matchAll(/accepted15327Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))].sort();
 need('Six exact used private aliases',eq(aliasNames,['actual_room_five_of_three','growing_emission','growing_next_cut','ng_cell','ng_old_inverse','nongrowing_next_cut'].sort()));
 for(const r of AP){
  const reference=F['reference/'+r.module+'.lean.txt'],provider=P.providers[r.module];
  need('Accepted API full source pin '+r.module+'.'+r.name,!!provider&&H.utf8(reference).length===provider.source.bytes&&H.sha256(reference)===provider.source.sha256&&provider.source.git_blob===r.source.git_blob);
  need('Whole consulted declaration '+r.module+'.'+r.name,reference.includes(r.whole_declaration)&&r.whole_declaration.startsWith(r.header)&&H.utf8(r.whole_declaration).length===r.bytes&&H.sha256(r.whole_declaration)===r.sha256);
  need('Existing API attributed with zero new proof credit '+r.name,['ACCEPTED_WITH_INHERITED_QUALIFICATION','ACCEPTED_WITH_LITERAL_INHERITED_QUALIFICATION'].includes(r.status)&&r.credit.includes('zero new')&&!s.includes(r.whole_declaration));
 }
 need('Twenty-one complete API records from eight modules',AP.length===21&&new Set(AP.map(x=>x.module)).size===8);
 need('Only one actual predecessor selection per generic call',(s.match(/actual_seven_high_growing_predecessor\n/g)||[]).length===1&&(s.match(/actual_nongrowing_four_relation t n/g)||[]).length===1);
 need('Public balance used for all three cells',(s.match(/:= growing_actual_interior_balance q R/g)||[]).length===3);
 need('Accepted Pair selection applies to supplied same source',s.includes('actual_sixteen_family_first_bit_one\n      (t-1) R a (6+9*b) r roomR abit canR rawHead'));
 need('Four exact unique NG inverse calls',(s.match(/:=accepted15327Ten\[ng_old_inverse\]/g)||[]).length===4);
 need('Complete full map in both predicates',Object.values(C.predicates).every(x=>x.includes('(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)')));
 need('Both predicates retain Canonical and Admissible',Object.values(C.predicates).every(x=>x.includes('Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R)')));
 need('Outer predicate attaches whole generic on same r/R',C.predicates.FifteenThreeTwoSevenEarlierAt.endsWith('SevenElevenTenThirteenEarlierAt (t-1) R r'));
 need('Final reflected bit retained in generic predicate',C.predicates.SevenElevenTenThirteenEarlierAt.includes('(R b c f : Nat)')&&C.predicates.SevenElevenTenThirteenEarlierAt.includes('b<2 ∧ c<2 ∧ f<2')&&C.predicates.SevenElevenTenThirteenEarlierAt.includes('SevenColumn.carry (7+9*c) f=c'));
 need('Width-seven/eight implications remain conditional',s.includes('(R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)'));
 need('No false arbitrary generic f selection',!C.predicates.SevenElevenTenThirteenEarlierAt.includes('∧ f=c ∧')&&!C.predicates.SevenElevenTenThirteenEarlierAt.includes('∧ f=b ∧'));
 need('Outer physical nongrowing cuts all delay minus one',[1,2,3,4].every(i=>new RegExp('actualState R \\(columnSum r R\\) '+i+'=⟨0,[01],[01],-1,true⟩').test(C.predicates.FifteenThreeTwoSevenEarlierAt)));
 need('New selected width and fifth consequences are explicit',C.predicates.FifteenThreeTwoSevenEarlierAt.includes('∧ 10≤n ∧ 5≤t')&&C.predicates.FifteenThreeTwoSevenEarlierAt.includes('R=n ∧ 10≤R')&&C.predicates.FifteenThreeTwoSevenEarlierAt.includes('columnSum r R 4≤9 ∧ (R=10 → columnSum r R 4≤8)'));
 need('All same-history overlap proof steps retained',s.includes('have collision:=far4')&&s.includes('have widthE8 : K=8:=by omega')&&s.includes('have fEq : f=c:=cornerE8 widthE8')&&s.includes('have fourteen : q 4=14')&&s.includes('have forced : carry q 6=1'));
 need('No added age premise or claimed whole exclusion',!th.some(x=>/impossible|False/.test(x))&&!Object.values(C.theorems).some(x=>/→\s*False|:\s*False/.test(x)));
 need('No pending imports and exact131+one scope',P.accepted_provider_count===131&&Object.keys(P.providers).length===131&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0&&P.target_count===1&&P.node_count===132);
 for(const[n,p]of Object.entries(P.providers))need('Literal inherited accepted provider '+n,eq(p,O.providers[n]));
 need('Only baseline accepted table used',P.literal_provider_origin.plan==='a89da9c8d931047b755f663393374104d0fc0356'&&P.literal_provider_origin.selected_from_accepted_table_only&&P.literal_provider_origin.all_selected_rows_literal);
 const sourceImports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 need('Exact direct imports',eq(sourceImports,T.imports)&&eq(sourceImports,['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn','P196.Actual196FourteenSourceEighteenOneGrowing','P196.Direct196Overflow.BForbiddenEightTwoPair']));
 need('Audit imports only current target',eq([...u.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]));
 let seen=new Set(),valid=true;
 for(const n of P.topological_order){const ds=P.graph[n];if(seen.has(n)||!ds||!ds.every(d=>seen.has(d)||['Std','Lean'].includes(d)))valid=false;seen.add(n);}
 need('Exact topological132-node plan',valid&&seen.size===132&&seen.has(mod)&&Object.keys(P.graph).length===132);
 for(const[n,p]of Object.entries(P.providers))need('Exact inherited import edges '+n,eq(P.graph[n],p.imports));
 const reachable=new Set(),roots=new Set();function visit(n){if(['Std','Lean'].includes(n)){roots.add(n);return;}if(reachable.has(n))return;reachable.add(n);(P.graph[n]||[]).forEach(visit);}visit(mod);
 need('Minimal actual reachable scope',reachable.size===132&&eq([...reachable].sort(),Object.keys(P.graph).sort())&&eq([...roots].sort(),['Lean','Std']));
 const scalar=new Function(F['local_scalar_program.js'])(),raw=JSON.parse(F['local_scalar_results.json']);
 need('Original local inverse evidence reproduced',eq(scalar([15,3,2,7]),raw.profiles15327)&&eq(scalar([7,11,10,13]),raw.profiles7111013));
 need('Only15327 local NG profile retained',eq(raw.profiles15327,[{mode:'NG',head:[7,11,10,13],low:[0,1,1,1],far:[1,1,1,0]}]));
 need('7111013 raw modes preserved before old exclusions',raw.profiles7111013.length===17&&raw.profiles7111013.filter(x=>x.mode==='NG').length===1&&raw.profiles7111013.filter(x=>x.mode==='G').length===16);
 const selected=raw.profiles7111013.filter(x=>x.mode==='G'&&x.head[1]===13);
 need('All eight selected growing bit combinations retained',selected.length===8&&selected.every(x=>x.head[0]===16&&[6,15].includes(x.head[2])&&[7,16].includes(x.head[3])&&eq(x.low,[1,1,x.far[1],x.far[2]])&&x.far[0]===1));
 const corners=new Function(F['corner_program.js'])()(),storedCorners=JSON.parse(F['corner_results.json']);
 need('Complete physical corner evidence reproduced',eq(corners,storedCorners));
 need('All twelve width4..6 reflection contradictions',corners.mirrorFailures.length===12&&corners.mirrorFailures.every(x=>x.contradicts));
 for(const r of [...corners.corners,...corners.free]){
  need('Finite admissible source head/ports '+[r.kind,r.b,r.c,r.f].join('/'),r.admissible&&r.mode===1&&eq(r.emitted,[7,11,10,13])&&eq(r.low,[1,1,r.b,r.c])&&eq(r.far,[1,r.b,r.c,r.f]));
  if(r.R===7)need('Retained width7 constraint '+r.b,r.c===1&&r.f===r.b);
  if(r.R===8)need('Retained width8 constraint '+r.b+'/'+r.c,r.f===r.c);
 }
 need('Eight free-bit width9 local examples',corners.free.length===8&&new Set(corners.free.map(x=>[x.b,x.c,x.f].join())).size===8);
 const two=new Function(F['two_step_corner_program.js'])()(corners),savedTwo=JSON.parse(F['two_step_corner_results.json']);
 need('Full same-local-row two-step evidence reproduced',eq(two,savedTwo));
 for(const r of two){
  need('Same image NG mode and head '+[r.sourceWidth,r.b,r.c,r.f].join('/'),r.ngMode===0&&eq(r.image.slice(0,4),[7,11,10,13])&&eq(r.imageLow,[0,1,1,1]));
  if(r.sourceWidth<9)need('Generic small corner fails required outer far4 '+[r.sourceWidth,r.b,r.c,r.f].join('/'),!r.requiredNgFar4Zero&&r.imageFar[3]===1&&eq(r.ngFourHead,[15,3,2,8]));
  else need('Nonempty local width10 combined boundary '+[r.b,r.c,r.f].join('/'),r.image.length===10&&r.image[4]===7+r.f&&r.image[4]<=8&&r.requiredNgFar4Zero&&eq(r.imageFar,[1,1,1,0])&&eq(r.ngFourHead,[15,3,2,7]));
 }
 const refinement=JSON.parse(F['width_refinement.json']);let forward=F['original_draft/BFifteenThreeTwoSevenReturn.lean'],inverse=s;
 for(const x of refinement.changes){need('Unique recorded author refinement old fragment',forward.split(x.old).length===2);forward=forward.replace(x.old,x.new);}
 for(const x of [...refinement.changes].reverse()){need('Unique recorded author refinement selected fragment',inverse.split(x.new).length===2);inverse=inverse.replace(x.new,x.old);}
 need('Whole intentional refinement forward/inverse',forward===s&&inverse===F['original_draft/BFifteenThreeTwoSevenReturn.lean']);
 need('Generic7111013 theorem/predicate unchanged from initial draft',s.split('def FifteenThreeTwoSevenEarlierAt')[0]===F['original_draft/BFifteenThreeTwoSevenReturn.lean'].split('def FifteenThreeTwoSevenEarlierAt')[0]);
 const survey=JSON.parse(F['SCOPE_AND_OWNERSHIP.json']);
 need('Bounded exact-name dedup snapshots retained',survey.actual_searches.length===2&&survey.actual_searches.every(x=>x.result.structuredContent.results.length===0));
 need('Current Root95 ownership and separate authored contribution retained',survey.comments.some(x=>x.id===8112003308)&&survey.comments.some(x=>x.id===8195182063)&&survey.upstream_only===true);
 const ancestry=F['reference/survey_OuterOneZeroAncestry.lean.txt'];
 need('Nonapplicable older structured profile preserved only as survey',ancestry.includes('5 + 9')||ancestry.includes('5+9'));
 need('English-only repository explanations',!/[一-鿿]/.test(F['MATHEMATICAL_ARGUMENT.md']+F['FUTURE_BOUNDARY.md']));
 need('All twenty author semantic assessments retained',A.length===20&&A.every(x=>x.status==='AUTHOR_MATHEMATICAL_ASSESSMENT'));
 need('No native/restoration/replay claim',P.status==='SOURCE_ONLY_UNCOMPILED'&&P.native_actions===0&&P.checker_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.restoration_actions===0&&P.original_transition_queries===0);
 return {schema:'p196.15327.author-source-checks.v1',status:rows.every(x=>x.passed)?'AUTHOR_STATIC_CHECKS_PASS_SOURCE_ONLY':'AUTHOR_CHECK_FINDING',passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,assessments:A,source:T.source,audit:T.audit,plan:I.selected_pins['dependency_plan.json'],independent_peer:'PENDING',native:'NOT_INVOKED',qualification:'Executed deterministic author text/API/graph/local-scalar checks only; no Lean compilation, kernel replay, accepted-proof replay, provider acquisition, or actual-orbit query.'};
}
return check(I);
