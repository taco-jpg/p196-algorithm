export function review(B,pin) {
 const checks=[], equations=[];
 const ok=(name,value,detail=null)=>checks.push({name,ok:!!value,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=s=>s.replace(/\s/g,'');
 const S=B.source,A=B.audit,D=JSON.parse(B.edges),O=JSON.parse(B.author),I=JSON.parse(B.original_input);
 const expected={source:'fd4c0168c8ab96ace93e313e112a77b7defe6b30',audit:'ba3057fe971f4b54f0e08b69884fa9b6b36b3b6e',edges:'34aa727a2a4ca87b48de5f13551f56600175b55f',author:'4f484e6ac5fcd8af6b4a47ead4619a9cfba39980',original_input:'ef19d6531d203d2684b14a5a29211e21310d49ba',tree_inspector:'e376406da595e1c8ca7549b614adaac30edb4a73',code_cert:'f1234771c7942a5af9dc0f08731f2f2c1e9818c0',membership_map:'3f4738c71352db1423f5dc219426df30fd5492eb'};
 for(const[k,id]of Object.entries(expected))ok('complete original input '+k,pin(B[k]).blob===id);
 const imports=[...S.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 ok('Std-only source import',eq(imports,['Std']));
 ok('audit imports only exact candidate',eq([...A.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),['P196.Direct196Overflow.High1617139LocalCycle']));
 ok('explicit namespace and autoImplicit false',S.includes('namespace Direct196Overflow.High1617139LocalCycle')&&S.includes('set_option autoImplicit false'));
 ok('source-only limitation preserved',S.includes('SOURCE_ONLY_UNCOMPILED')&&S.includes('NOT a periodic actual196 orbit')&&S.includes('without a common symmetric width or global digit row'));
 ok('no proof holes or native decision escape',!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(S));
 const names=['cycle_port_equations','closed_cycle_and_growth_count','ingress_from_high'];
 const declarations=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)\s*:/gm)].map(m=>m[1]);
 ok('exact three public theorem declarations',eq(declarations,names));
 ok('exact finite decide proofs',names.every(n=>new RegExp('theorem '+n+'[\\s\\S]*?:= by\\n  decide').test(S))&&(S.match(/:= by\n  decide/g)||[]).length===3);
 ok('finite predicate decidability supplied without custom axiom',S.includes('instance (e : LocalEdge) : Decidable (EdgeEquations e) := by\n  unfold EdgeEquations\n  infer_instance'));
 ok('exact structure fields',/structure LocalEdge where\s+growing : Bool\s+target : List Nat\s+source : List Nat\s+low : List Nat\s+far : List Nat\s+deriving Inhabited/.test(S));
 function matching(s,start){
  let depth=0;
  for(let i=start;i<s.length;i++){if(s[i]==='(')depth++;else if(s[i]===')'){depth--;if(depth===0)return i;}}
  throw Error('unbalanced annotation');
 }
 function stripOuter(s){s=s.trim();while(s.startsWith('(')&&matching(s,0)===s.length-1)s=s.slice(1,-1).trim();return s;}
 for(const n of names){
  const src=S.slice(S.indexOf('theorem '+n+' :')+('theorem '+n+' :').length);
  const ty=src.slice(0,src.indexOf(':= by')).trim();
  const ai=A.indexOf('#check (@'+n+' :');ok('one full audited type '+n,ai>=0&&A.indexOf('#check (@'+n+' :',ai+1)===-1);
  const st=A.indexOf('(',ai),end=matching(A,st),inside=A.slice(st+1,end),atype=inside.slice(inside.indexOf(':')+1).trim();
  ok('complete type equality '+n,compact(ty)===compact(atype));
 }
 const fullNames=names.map(n=>'Direct196Overflow.High1617139LocalCycle.'+n);
 ok('source exact three axiom endpoints',eq([...S.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),fullNames));
 ok('audit exact four axiom endpoints',eq([...A.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[...names,'EdgeEquations']));
 const pred=S.slice(S.indexOf('def EdgeEquations (e : LocalEdge) : Prop :=')+'def EdgeEquations (e : LocalEdge) : Prop :='.length,S.indexOf('\ninstance (e : LocalEdge)')).trim();
 const ex=A.slice(A.indexOf('example (e : LocalEdge) : EdgeEquations e =')+'example (e : LocalEdge) : EdgeEquations e ='.length,A.indexOf(':= rfl')).trim();
 ok('one complete expanded predicate equality',A.includes('example (e : LocalEdge) : EdgeEquations e =')&&compact(stripOuter(pred))===compact(stripOuter(ex)));
 ok('predicate exact dimensions and incoming conditions',['e.target.length=4','e.source.length=4','e.low.length=5','e.far.length=5','1≤e.source.getD 0 0','e.low.getD 0 0=0','e.far.getD 0 0=(if e.growing then 1 else 0)'].every(s=>pred.includes(s)));
 ok('predicate both complete finite domains',pred.includes('∀ j : Fin 5')&&pred.includes('∀ i : Fin 4'));
 function rows(name){
  const start=S.indexOf('def '+name+' : List LocalEdge := [');
  const end=S.indexOf('\n]',start);
  const text=S.slice(start,end);
  const re=/⟨(true|false),\s*(\[[^\]]*\]),\s*(\[[^\]]*\]),\s*(\[[^\]]*\]),\s*(\[[^\]]*\])⟩/g;
  return [...text.matchAll(re)].map(m=>({growing:m[1]==='true',target:JSON.parse(m[2]),source:JSON.parse(m[3]),low:JSON.parse(m[4]),far:JSON.parse(m[5])}));
 }
 const cycle=rows('cycle'),ingress=rows('ingress');
 ok('source exact36 plus4 rows',cycle.length===36&&ingress.length===4);
 ok('data exact36 plus4 rows',D.cycle.length===36&&D.ingress.length===4&&D.cycle_length===36);
 ok('source cycle has36 distinct target vertices',new Set(cycle.map(e=>e.target.join(','))).size===36);
 for(const [section,rs]of [['cycle',cycle],['ingress',ingress]])for(const[index,e]of rs.entries()){
  const id=section+'['+index+']',d=D[section][index],w=d.witness;
  ok(id+' exact complete source/data row',eq(e,{growing:d.mode==='G',target:d.target,source:d.source,low:w.low,far:w.upper}));
  ok(id+' nested data agrees',w.mode===d.mode&&eq(w.source,d.source)&&['G','NG'].includes(d.mode));
  ok(id+' four/four/five/five dimensions',e.target.length===4&&e.source.length===4&&e.low.length===5&&e.far.length===5);
  ok(id+' integer nonnegative coefficients',e.source.concat(e.target).every(x=>Number.isInteger(x)&&x>=0&&x<=18));
  ok(id+' positive source head',e.source[0]>=1);
  ok(id+' incoming low zero',e.low[0]===0);
  ok(id+' outer mode carry',e.far[0]===(e.growing?1:0));
  for(let j=0;j<5;j++)ok(id+' low/far bit '+j,[0,1].includes(e.low[j])&&[0,1].includes(e.far[j]));
  const cells=[];
  for(let i=0;i<4;i++){
   const q=e.source[i],lowOut=Math.floor((q+e.low[i])/10),farOut=Math.floor((q+e.far[i+1])/10);
   const emitted=e.growing?(i===0?1+q%10:(q+e.low[i])%10+(e.source[i-1]+e.far[i])%10):(q+e.low[i])%10+(q+e.far[i+1])%10;
   ok(id+' lower recurrence '+i,e.low[i+1]===lowOut);
   ok(id+' reverse upper recurrence '+i,e.far[i]===farOut);
   ok(id+' exact '+(e.growing?'G':'NG')+' emission '+i,e.target[i]===emitted);
   cells.push({index:i,coefficient:q,low_in:e.low[i],low_out:lowOut,far_in:e.far[i+1],far_out:farOut,emitted,target:e.target[i]});
  }
  equations.push({section,index,...e,cells});
 }
 for(let i=0;i<36;i++)ok('exact cycle source-to-next-target '+i,eq(cycle[i].source,cycle[(i+1)%36].target));
 ok('exact14 growing cycle edges',cycle.filter(e=>e.growing).length===14&&D.growing_edges===14);
 ok('four-edge ingress starts at literal high tuple',eq(ingress[0].target,[16,17,13,9])&&eq(D.root,[16,17,13,9]));
 for(let i=0;i<3;i++)ok('exact ingress adjacency '+i,eq(ingress[i].source,ingress[i+1].target));
 ok('ingress ends at cycle start',eq(ingress[3].source,cycle[0].target));
 const g9=cycle.filter(e=>e.growing&&e.source[0]===9);
 ok('legal G source head9/low1zero retained',g9.length>0&&g9.every(e=>e.low[1]===0&&e.far[0]===1&&e.far[1]===1));
 ok('original author static claims align only with computation',O.status==='SOURCE_ONLY_UNCOMPILED'&&O.equations===true&&O.closed===true&&O.ingress===true&&O.cycle_length===36&&O.ingress_length===4&&O.growth_count===14&&O.source_theorems===3&&O.full_audit_types===3&&O.expanded_predicates===1&&O.not_actual_orbit_cycle===true&&O.native_actions===0);
 ok('data explicitly denies physical lift/width symmetry',D.status==='LOCAL_RELAXATION_ONLY_NO_ACTUAL_ORBIT_CYCLE'&&D.no_width_symmetry===true&&D.no_single_physical_lift_claim===true&&D.native_actions===0);
 ok('data exact original membership input',D.original_input_blob===pin(B.original_input).blob);
 ok('existing exact CodeCert base19 leading-one semantics',B.code_cert.includes('def codeStep (a d : Nat) : Nat := 19 * a + d')&&B.code_cert.includes('theorem wordCode_eq (w : List Nat) : wordCode w = w.foldl codeStep 1 := rfl'));
 const inspect=new Function(B.tree_inspector+';return inspectForward;')();
 const membership=inspect(I.data,cycle.map(e=>e.target.slice(0,3)));
 ok('existing4194 literal tree intact',membership.definition_count===17&&membership.key_count===4194&&membership.unique_count===4194&&membership.strictly_sorted===true);
 for(const[i,r]of membership.results.entries())ok('cycle triple present in existing4194 '+i,r.value!==null,{word:r.word,key:r.key,rank:r.value});
 ok('data existing4194 claim validated as membership only',D.all_cycle_three_prefixes_in_existing4194===true&&membership.results.every(r=>r.value!==null));
 return {schema:'p196.high1617139.local-cycle-independent-checks.v1',status:checks.every(c=>c.ok)?'PASS_SOURCE_DATA_SPEC_NATIVE_NOT_RUN':'FINDING',passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,equations,membership,full_theorems:3,predicate_bodies:1,cycle_edges:36,ingress_edges:4,growing_cycle_edges:14,lean_compilation_performed:false,accepted_certificate_replay:false,new_closure_computation:false,physical_lift_claim:false,actual_orbit_cycle_claim:false,new_native_actions:0};
}
