function Critical378ScalarReview() {
  function insist(p,m) { if(!p) throw Error(m); }
  function poly(tokens,n) {
    let p=0;
    const zero=()=>Array(n+1).fill(0n);
    const add=(a,b)=>a.map((v,i)=>v+b[i]);
    const mul=(a,b)=>{ const av=a.slice(0,n).some(x=>x!==0n), bv=b.slice(0,n).some(x=>x!==0n); insist(!(av&&bv),"Nonlinear expression"); return av?a.map(x=>x*b[n]):b.map(x=>x*a[n]); };
    function atom() {
      const t=tokens[p++];
      if(t==="(") { const r=sum(); insist(tokens[p++]===")","Missing right parenthesis"); return r; }
      const r=zero();
      if(/^s\d+$/.test(t||"")) { const k=Number(t.slice(1)); insist(k<n,"Unknown scalar"); r[k]=1n; return r; }
      insist(/^\d+$/.test(t||""),"Invalid scalar token "+t); r[n]=BigInt(t); return r;
    }
    function product(){let r=atom();while(tokens[p]==="*"){p++;r=mul(r,atom());}return r;}
    function sum(){let r=product();while(tokens[p]==="+"){p++;r=add(r,product());}return r;}
    const r=sum();insist(p===tokens.length,"Trailing expression tokens");return r;
  }
  function expression(raw,n) { const t=raw.match(/s\d+|\d+|[()+*]/g)||[]; insist(t.join("")===raw.replace(/\s/g,""),"Unparsed scalar expression");return poly(t,n); }
  function atoms(raw,n) { if(raw.trim()==="False")return [{op:"false",p:Array(n+1).fill(0n)}]; return raw.split("∧").map(part=>{const m=part.trim().match(/^(.*?)\s*(≤|=|<|≠)\s*(.*?)$/);insist(m,"Unparsed scalar formula "+part);const a=expression(m[1],n),b=expression(m[3],n);return {op:m[2],p:a.map((v,i)=>v-b[i])};}); }
  function pkey(a){return a.op+":"+a.p.map(String).join(",");}
  const evalPoly=(p,x)=>p.reduce((v,c,i)=>v+c*(i<x.length?BigInt(x[i]):1n),0n);
  function holds(a,x){const v=evalPoly(a.p,x);return a.op==="="?v===0n:a.op==="≤"?v<=0n:a.op==="<"?v<0n:a.op==="≠"?v!==0n:false;}
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a||1n;}
  function primitive(row){let d=0n;for(const x of row)d=gcd(d,x);if(row.every(x=>x===0n))return row;row=row.map(x=>x/d);const first=row.find(x=>x!==0n);return first<0n?row.map(x=>-x):row;}
  function reduceRows(rows,n) {
    const basis=[];
    for(let row of rows.map(primitive)) {
      for(const b of basis) { const a=row[b.pivot]; if(a!==0n)row=primitive(row.map((v,i)=>v*b.row[b.pivot]-a*b.row[i])); }
      const pivot=row.findIndex(x=>x!==0n); if(pivot>=0)basis.push({pivot,row});
      basis.sort((a,b)=>a.pivot-b.pivot);
    }
    return basis;
  }
  function equalConsequence(eq,goal,n) {
    const basis=reduceRows(eq.map(a=>a.p),n);
    if(basis.some(b=>b.pivot===n))return {pass:true,inconsistent:true,basis:basis.map(b=>({pivot:b.pivot,row:b.row.map(String)}))};
    let row=goal.p.slice();
    for(const b of basis){const a=row[b.pivot];if(a!==0n)row=primitive(row.map((v,i)=>v*b.row[b.pivot]-a*b.row[i]));}
    return {pass:row.every(x=>x===0n),inconsistent:false,basis:basis.map(b=>({pivot:b.pivot,row:b.row.map(String)}))};
  }
  function actualToScalar(raw,variables) {
    let s=raw;
    for(const v of [...variables].sort((a,b)=>b.actual.length-a.actual.length)) s=s.split(v.actual).join("§"+v.name+"§");
    return s.replace(/§(s\d+)§/g,"$1");
  }
  function review(t) {
    const n=t.variables.length;
    insist(t.variables.every((v,i)=>v.name==="s"+i),"Scalar variable order");
    const premise=t.premises.flatMap(p=>atoms(p.scalar_type,n)),goals=atoms(t.scalar_goal,n);
    for(const p of t.premises) {
      const actual=atoms(actualToScalar(p.actual_type,t.variables),n),scalar=atoms(p.scalar_type,n);
      insist(JSON.stringify(actual.map(pkey))===JSON.stringify(scalar.map(pkey)),"Premise substitution mismatch "+t.name+"/"+p.actual_name);
    }
    insist(JSON.stringify(atoms(actualToScalar(t.actual_goal,t.variables),n).map(pkey))===JSON.stringify(goals.map(pkey)),"Goal substitution mismatch "+t.name);
    const linear=goals.every(g=>g.op==="="&&equalConsequence(premise.filter(p=>p.op==="="),g,n).pass);
    if(linear)return {name:t.name,mode:"EXACT_INTEGER_LINEAR_EQUALITY_CONSEQUENCE",substitution:true,goals:goals.length,certificates:goals.map(g=>equalConsequence(premise.filter(p=>p.op==="="),g,n))};
    const lower=Array(n).fill(0),upper=Array(n).fill(null);
    for(let iteration=0;iteration<n+2;iteration++) {
      let changed=false;
      for(const a of premise) {
        const variants=a.op==="="? [a.p,a.p.map(x=>-x)]:a.op==="≤"?[a.p]:a.op==="<"?[a.p.map((x,i)=>x+(i===n?1n:0n))]:[];
        for(const r of variants)for(let k=0;k<n;k++)if(r[k]>0n) {
          let rhs=-r[n],known=true;
          for(let j=0;j<n;j++)if(j!==k&&r[j]!==0n) {
            if(r[j]<0n&&upper[j]===null){known=false;break;}
            rhs-=r[j]*BigInt(r[j]>0n?lower[j]:upper[j]);
          }
          if(known&&rhs>=0n){const v=Number(rhs/r[k]);if(upper[k]===null||v<upper[k]){upper[k]=v;changed=true;}}
        }
      }
      if(!changed)break;
    }
    insist(upper.every(x=>Number.isInteger(x)&&x>=0&&x<=40),"Unbounded source arithmetic requires explicit symbolic review "+t.name);
    let candidates=1;for(const u of upper)candidates*=u+1;
    insist(candidates<=30000000,"Focused arithmetic domain too large");
    let tested=0,satisfying=0;const goalRows=new Set();const x=Array(n).fill(0);
    function walk(k) {
      if(k===n){tested++;if(premise.every(a=>holds(a,x))){satisfying++;insist(goals.every(a=>holds(a,x)),"Scalar counterexample "+t.name+":"+JSON.stringify(x));goalRows.add(JSON.stringify(x));}return;}
      for(let v=0;v<=upper[k];v++){x[k]=v;walk(k+1);}
    }
    walk(0);insist(satisfying>0||goals.every(g=>g.op==="false"),"Vacuous transition was not declared an obstruction");
    return {name:t.name,mode:"EXHAUSTIVE_SCALAR_NAT_DOMAIN_DERIVED_FROM_LITERAL_HYPOTHESES",substitution:true,upper_bounds:upper,tested,satisfying,goal_rows:satisfying<=64?[...goalRows].map(JSON.parse):null,qualification:"A bounded source-level arithmetic cross-check, not a Lean compilation or actual-row existence assertion."};
  }
  return {review,atoms,pkey};
}

function Critical378SourceReviewTools(U) {
  const rows=[];
  function check(name,pass,details=null){rows.push({name,pass:!!pass,details});}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function identity(body){const r=U.rawIdentity(U.utf8Encode(body,33554432));return {bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256};}
  function pin(r){return {bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
  function record(label,o){check(label+" full byte identity",typeof o?.body==="string"&&same(identity(o.body),pin(o.record)),o?.record);return o?.body;}
  function unique(text,needle){return text.split(needle).length===2;}
  function declaration(source,name,privateOnly=false){
    const head=(privateOnly?"private theorem ":"theorem ")+name;
    const start=source.indexOf(head);if(start<0)return null;
    const rest=source.slice(start+head.length),next=rest.search(/\n(?:private theorem |theorem |#print |end |\/-)/);
    return source.slice(start,next<0?source.length:start+head.length+next).trimEnd();
  }
  function header(source,name,privateOnly=false){const d=declaration(source,name,privateOnly);return d?d.slice(0,d.indexOf(" := by")).trimEnd():null;}
  function inverse(label,v) {
    record(label+" initial",v.before);record(label+" selected",v.after);
    let current=v.before.body,edits=0;
    for(const [i,s] of v.stages.entries()){
      record(label+" stage"+i+" before",s.before);record(label+" stage"+i+" after",s.after);
      check(label+" stage"+i+" adjacency",current===s.before.body);
      const ordered=s.edits.every((e,j)=>!j||s.edits[j-1].offset_utf16>=e.offset_utf16);
      check(label+" stage"+i+" positioned descending edits",ordered);
      for(const [j,e]of s.edits.entries()){
        check(label+" stage"+i+" edit"+j+" removed bytes",current.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed);
        current=current.slice(0,e.offset_utf16)+e.inserted+current.slice(e.offset_utf16+e.removed.length);edits++;
      }
      check(label+" stage"+i+" exact forward",current===s.after.body);
      let back=current;
      for(const [j,e]of [...s.edits].reverse().entries()){
        check(label+" stage"+i+" reverse"+j+" inserted bytes",back.slice(e.offset_utf16,e.offset_utf16+e.inserted.length)===e.inserted);
        back=back.slice(0,e.offset_utf16)+e.removed+back.slice(e.offset_utf16+e.inserted.length);
      }
      check(label+" stage"+i+" exact reverse",back===s.before.body);
    }
    check(label+" complete selected body",current===v.after.body);
    return {stages:v.stages.length,positions:edits};
  }
  function firstPacket(q,M){
    for(const k of ["before","pruned","after","audit","foundation","utility"])record("first "+k,q[k]);
    const b=q.before.body,a=q.after.body;
    check("first exact original/source/audit pins",q.before.record.computed_git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5"&&q.after.record.computed_git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&q.audit.record.computed_git_blob==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0");
    const optionLines=s=>s.split("\n").filter(x=>/^(import |open |set_option |namespace |end |#print axioms )/.test(x));
    check("first import/options/namespaces/queries literal",same(optionLines(b),optionLines(a)));
    check("first exactly seventeen scalar descriptors",q.scalar_transitions.length===17);
    const originals=[...b.matchAll(/^private theorem (\S+)/gm)].map(x=>x[1]);
    check("first original seven generic helpers",originals.length===7);
    for(const name of originals)check("first literal helper "+name,declaration(b,name,true)===declaration(a,name,true));
    check("first two public declarations",same([...a.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),["nongrowing_predecessor_prefix","growing_predecessor_prefix"]));
    const typeRows=q.types.full_statements;
    check("first complete full6+6 argument arities",same(typeRows.map(r=>r.explicit_arguments),[6,6]));
    for(const t of typeRows){
      const name=t.endpoint.split(".").pop();
      check("first exact complete header "+name,header(b,name)===t.public_header&&header(a,name)===t.public_header);
      check("first unchanged complete imported example "+name,unique(q.audit.body,t.full_block));
      check("first full six-argument application "+name,t.argument_names.length===6&&t.full_call.endsWith(" "+t.argument_names.join(" ")));
      const body=declaration(a,name);
      check("first public recursive-carry arithmetic is not passed to omega "+name,!/\bomega\b/.test(body));
      check("first six explicit finite width witnesses "+name,[0,1,2,3,4,5].every(i=>body.includes("(by decide : "+i+" < 6) hL")));
      check("first clears all superseded list hypotheses "+name,["hp","hp1","hp2","hp3","hp4","hp5"].every(x=>body.includes("clear "+x+"\n")));
    }
    const math=[];
    for(const t of q.scalar_transitions){
      check("first exact scalar lemma "+t.name,unique(a,t.lemma_body));
      check("first exact scalar application "+t.name,unique(a,t.application));
      check("first scalar-only arithmetic "+t.name,!/\b(?:carry|backCarry|backOutput|nextColumns|Admissible|q|L)\b/.test(t.lemma_body)&&t.lemma_body.endsWith("  omega\n"));
      const expected="exact "+t.name+" "+t.variables.map(v=>"("+v.actual+")").join(" ")+" "+t.premises.map(p=>p.actual_name).join(" ");
      check("first all literal scalar actual arguments "+t.name,t.application.replace(/\s+/g," ").trim()===expected);
      let r;try{r=M.review(t);check("first exact scalar arithmetic "+t.name,true,{mode:r.mode,tested:r.tested??null,satisfying:r.satisfying??null});}catch(e){r={name:t.name,error:String(e)};check("first exact scalar arithmetic "+t.name,false,r);} math.push(r);
    }
    check("first no proof escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(a.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
    const iv=inverse("first full original-to-selected inverse",q.inverse);
    check("first full inverse counts",iv.stages===5&&iv.positions===85);
    return {math,inverse:iv,original_helpers:originals};
  }
  return {rows,check,same,identity,pin,record,unique,declaration,header,inverse,firstPacket};
}

function Critical378SecondScalarReview(M) {
  function need(x,m){if(!x)throw Error(m);}
  function neg(s){return s.replace(/^¬\s+(.+?)\s*=\s*(.+)$/,"$1 ≠ $2");}
  function replaceActual(s,vs){for(const v of [...vs].sort((a,b)=>b.actual.length-a.actual.length))s=s.split(v.actual).join("§"+v.name+"§");return s.replace(/§(s\d+)§/g,"$1");}
  function review(t){
    if(t.name!=="scalar_g8")return M.review({...t,premises:t.premises.map(p=>({...p,actual_type:neg(p.actual_type),scalar_type:neg(p.scalar_type)}))});
    const n=t.variables.length;need(n===3,"Positive sum variable count");
    const eq=M.atoms(t.premises[0].scalar_type,n)[0],pos=M.atoms(t.premises[1].scalar_type,n)[0],goal=M.atoms(t.scalar_goal,n)[0];
    need(eq.op==="="&&pos.op==="<"&&goal.op==="<","Positive sum comparator schema");
    for(const p of t.premises)need(JSON.stringify(M.atoms(replaceActual(p.actual_type,t.variables),n).map(M.pkey))===JSON.stringify(M.atoms(p.scalar_type,n).map(M.pkey)),"Positive sum premise substitution");
    need(JSON.stringify(M.atoms(replaceActual(t.actual_goal,t.variables),n).map(M.pkey))===JSON.stringify(M.atoms(t.scalar_goal,n).map(M.pkey)),"Positive sum goal substitution");
    const certificate=eq.p.map((x,i)=>-x+pos.p[i]+(i===n?1n:0n)+(i===1?-1n:0n));
    const conclusion=goal.p.map((x,i)=>x+(i===n?1n:0n));
    need(certificate.every((x,i)=>x===conclusion[i]),"Positive sum exact linear certificate");
    return {name:t.name,mode:"EXACT_NAT_NONNEGATIVITY_AND_INTEGER_LINEAR_CERTIFICATE",substitution:true,certificate:{equality_multiplier:"-1",positive_hypothesis_multiplier:"1",implicit_nonnegative_variable:"s1",goal_vector:conclusion.map(String)},qualification:"Strict integer inequality uses x<y iff x+1<=y. No bound or finite actual-row model is assumed."};
  }
  return {review};
}

function reviewCritical378Second(q,S,M2) {
  const {check,same,record,unique,declaration,header}=S;
  for(const k of ["before","after","audit","utility"])record("second "+k,q[k]);
  check("second exact old/new/audit pins",q.before.record.computed_git_blob==="0d7de2c1a20d5954dca44f97fa33f4044b2cbe5a"&&q.after.record.computed_git_blob==="9cee5f34b621bf38ed279e395b10b9eaa441e5e6"&&q.audit.record.computed_git_blob==="0fcd49d085605f731d8e74ec02538bedc2262489");
  for(const name of ["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","g_relation","g_emission"])check("second literal generic helper "+name,declaration(q.before.body,name,true)===declaration(q.after.body,name,true));
  check("second scalar arithmetic count10",q.scalar_transitions.length===10);
  const math=[];
  for(const t of q.scalar_transitions){
    check("second scalar lemma literal "+t.name,unique(q.after.body,t.lemma_body));
    check("second scalar application literal "+t.name,unique(q.after.body,t.application));
    check("second only Nat arithmetic "+t.name,!/\b(?:carry|backCarry|backOutput|nextColumns|Admissible|q|L)\b/.test(t.lemma_body)&&t.lemma_body.endsWith("  omega\n"));
    const call="exact "+t.name+" "+t.variables.map(v=>"("+v.actual+")").join(" ")+" "+t.premises.map(p=>p.actual_name).join(" ");
    check("second scalar argument order "+t.name,t.application.replace(/\s+/g," ").trim()===call);
    let r;try{r=M2.review(t);check("second scalar arithmetic "+t.name,true,{mode:r.mode,tested:r.tested??null,satisfying:r.satisfying??null});}catch(e){r={name:t.name,error:String(e)};check("second scalar arithmetic "+t.name,false,r);}math.push(r);
  }
  for(const name of ["ng_ninth_positive","g_ninth_positive","positive_ninth"])check("second actual private proof no omega "+name,!/\bomega\b/.test(declaration(q.after.body,name,true)));
  for(const st of q.scope_row.full_statements){const name=st.endpoint.split(".").pop();check("second exact public type "+name,header(q.before.body,name)===st.public_header&&header(q.after.body,name)===st.public_header);check("second public proof no omega "+name,!/\bomega\b/.test(declaration(q.after.body,name)));check("second complete imported caller "+name,unique(q.audit.body,st.full_block));}
  check("second full5+5+0",same(q.scope_row.full_statements.map(r=>r.explicit_arguments),[5,5,0]));
  check("whole numeric proof literal",declaration(q.before.body,"whole_x_word_no_numeric_predecessor")===declaration(q.after.body,"whole_x_word_no_numeric_predecessor"));
  const top=s=>s.split("\n").filter(l=>/^(import |namespace |open |set_option |#print axioms |end )/.test(l));
  check("second imports/options/namespaces/queries literal",same(top(q.before.body),top(q.after.body)));
  check("second no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(q.after.body.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
  const inverse=S.inverse("second complete proof inverse",q.inverse);
  check("second inverse1/3/30",inverse.stages===3&&inverse.positions===30);
  return {math,inverse};
}
function reviewCritical378WholeInverse(c,S) {
  const {check,same,pin,record,identity}=S,pool=c.inverse.pool;
  for(const[id,o]of Object.entries(pool)){record("whole pool "+id,o);check("pool key "+id,id===pin(o.record).computed_git_blob);}
  let stages=0,positions=0;
  for(const pair of c.inverse.pairs) {
    const before=pair.before_ref===null?{body:"",record:identity("")}:pool[pair.before_ref],after=pool[pair.after_ref];let cur=before.body;
    check("pair selects runtime "+pair.path,c.runtime.some(r=>r.path===pair.path&&r.body_ref===pair.after_ref));
    for(const[i,st]of pair.stages.entries()){
      const pre=st.before_ref===null?{body:"",record:identity("")}:pool[st.before_ref],post=pool[st.after_ref];
      check("stage adjacency "+pair.path+"/"+i,cur===pre.body);
      for(const[j,e]of st.edits.entries()){check("exact removed "+pair.path+"/"+i+"/"+j,cur.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed);cur=cur.slice(0,e.offset_utf16)+e.inserted+cur.slice(e.offset_utf16+e.removed.length);positions++;}
      check("exact forward "+pair.path+"/"+i,cur===post.body);let back=cur;
      for(const[j,e]of [...st.edits].reverse().entries()){check("exact reverse span "+pair.path+"/"+i+"/"+j,back.slice(e.offset_utf16,e.offset_utf16+e.inserted.length)===e.inserted);back=back.slice(0,e.offset_utf16)+e.removed+back.slice(e.offset_utf16+e.inserted.length);}
      check("exact reverse body "+pair.path+"/"+i,back===pre.body);stages++;
    }
    check("entire inverse pair "+pair.path,cur===after.body);
  }
  check("whole inverse19/26/133",c.inverse.pairs.length===19&&stages===26&&positions===133);
  check("nineteen unique runtime paths",c.runtime.length===19&&new Set(c.runtime.map(r=>r.path)).size===19);
  for(const row of c.runtime)check("runtime row and pooled exact identity "+row.path,!!pool[row.body_ref]&&same(pin(row.record),pin(pool[row.body_ref].record)));
  return {pairs:c.inverse.pairs.length,stages,positions,pool_bodies:Object.keys(pool).length};
}


function reviewCritical378Authority(c,s,controller,S,U) {
  const {check,same,pin,record}=S,pool=c.inverse.pool;
  const get=path=>{const row=c.runtime.find(x=>x.path===path);return JSON.parse(pool[row.body_ref].body);};
  const t=get("authority/failed378-retry-authority.original.json"),r=get("authority/failed378-root.original.json"),p=get("authority/failed378-peer.original.json"),h=s.retry_history;
  check("genuine failed authority pinned",pin(t.root_failure_review_record).computed_git_blob==="c662b3cccf87f877080ff78a0b4c9fcaa10ee962"&&pin(t.independent_failure_review_record).computed_git_blob==="4a6b1c8829efc53f38fe5251bb3c200544932b1b");
  check("three genuine failure statuses",t.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION"&&r.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"&&p.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION");
  check("complete failure execution join",same(t.execution,r.execution)&&same(t.execution,p.execution)&&same(t.execution,h.execution)&&t.execution.run_id===52125243745&&t.execution.job_id===161179168473&&t.execution.attempt===1&&t.execution.terminal_outcome==="FAILURE");
  check("zero historical proof/object acceptance",r.fresh_objects===0&&r.fresh_endpoints===0&&t.new_proof_credit===0&&t.new_project_object_credit===0&&p.mathematical_admission===false&&r.failed_stage==="01-compile"&&r.actual_native_stages===1);
  for(const[k,o]of Object.entries(t.originals))record("retained original378 "+k,o);
  const raw=t.originals.attempt,parsed=U.parseLosslessJSON(raw.body).value,cost=parsed.native_costs;
  const wall=cost.current_wall_seconds.source,cpu=cost.current_measured_child_cpu_seconds.source;
  check("original group-wall decimal exact",wall==="153.95206555099998");
  check("original measured-child-CPU decimal exact",cpu==="140.23218999999997");
  const ceil=x=>{check("positive exact decimal "+x,/^\d+\.\d+$/.test(x));const[a,b]=x.split(".");return BigInt(a)+(BigInt(b)>0n?1n:0n);};
  check("charge154/141 conservatively rounds originals",ceil(wall)===154n&&ceil(cpu)===141n);
  check("integers not relabeled measurements",t.charged_cost_derivation.charged_integers_are_measurements===false&&h.charged_cost_derivation.charged_integers_are_measurements===false);
  check("same prior in scope/root/peer/authority",same(t.charged_prior_native_costs,s.prior_native_costs)&&same(r.recovery_prior_debits,s.prior_native_costs)&&["attempts","wall_seconds","cpu_seconds"].every(k=>p.derived_conservative_retry_prior[k]===s.prior_native_costs[k]));
  check("same1200 caps throughout history",same(t.native_group_caps,s.native_group_caps)&&same(r.recovery_same_group_caps,s.native_group_caps)&&same(p.same_group_caps,s.native_group_caps));
  check("maximum1046wall/1059CPU remains",1200-s.prior_native_costs.wall_seconds===1046&&1200-s.prior_native_costs.cpu_seconds===1059);
  const process=JSON.parse(t.originals.failed_process.body),stage=JSON.parse(t.originals.failed_stage.body),attempt=JSON.parse(raw.body);
  check("genuine failed process not timeout",process.status==="FAILED"&&process.returncode===1&&process.timed_out===false);
  check("failed stage nullable originals preserved",stage.status==="FAILED"&&stage.process===null&&stage.context_after===null&&Object.keys(attempt.accepted_fresh_modules).length===0&&Object.keys(attempt.present_fresh_objects).length===0);
  check("genuine oldsource and Foundation-only initial epoch",stage.context_before["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.lean"].git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5"&&Object.keys(stage.context_before).length===8&&Object.keys(stage.direct_dependency_objects).length===1);
  check("process elapsed and whole-attempt wall are distinct",t.originals.failed_process.body.includes('"elapsed_seconds": 140.311872021')&&raw.body.includes('"current_wall_seconds": 153.95206555099998'));
  check("failure history body matches original Root copy",r.attempt_original.body===raw.body&&same(pin(r.attempt_original.record),pin(raw.record)));
  const exactTokens=[
    'authority["execution"] == root["execution"] == peer["execution"] == history["execution"]',
    'root["failed_source"] == history["failed_source"]',
    'root["failed_stage"] == history["failed_stage"] == "01-compile"',
    'authority["measured_cost_lexemes"] == history["measured_cost_lexemes"] == measured',
    'peer["original_cost_lexemes"]["current_wall_seconds"]',
    'peer["original_cost_lexemes"]["current_measured_child_cpu_seconds"]',
    'spec["source_control"]["selected_source_native_attempts"] == [0, 0, 0]',
    'all(r["source_native_acceptance"] is None for r in spec["targets"])'
  ];
  for(const token of exactTokens)check("literal runtime original join "+token,controller.includes(token));
  return {wall_lexeme:wall,cpu_lexeme:cpu,attempt_record:raw.record,charged_prior:s.prior_native_costs,max_new_wall:1046,max_new_CPU:1059,historical:get("authority/ancestry3-handoff.original.json"),selected:get("authority/ancestry3-retry378-handoff.json")};
}


function reviewCritical378Runtime(c,S) {
  const {check,same,pin}=S,pool=c.inverse.pool;
  const body=(rows,path)=>{const row=rows.find(x=>x.path===path);check("unique path "+path,rows.filter(x=>x.path===path).length===1);return pool[row.body_ref];};
  const file=body(c.runtime,"critical_ancestry3.py"),oldFile=body(c.baseline,"critical_ancestry3.py"),sf=body(c.runtime,"scope.json"),oldSf=body(c.baseline,"scope.json"),bf=body(c.runtime,"run-binding.inactive.json");
  const a=file.body,b=oldFile.body,s=JSON.parse(sf.body),old=JSON.parse(oldSf.body),binding=JSON.parse(bf.body);
  check("final selected runtime pins",file.record.computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49"&&sf.record.computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&bf.record.computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
  check("literal Python imports and class",same(a.split("\n").filter(l=>/^(import |from |class )/.test(l)),b.split("\n").filter(l=>/^(import |from |class )/.test(l))));
  const methods=raw=>{const out={},m=[...raw.matchAll(/^([ ]*)def ([A-Za-z_]\w*)\(/gm)];for(let i=0;i<m.length;i++){let end=raw.length;for(let j=i+1;j<m.length;j++)if(m[j][1].length<=m[i][1].length){end=m[j].index;break;}out[m[i][2]]=raw.slice(m[i].index,end).trimEnd();}return out;};
  const am=methods(a),bm=methods(b),changed=new Set(["load_spec","check_binding","remaining","measured_costs","prepare","run","close_receipt"]);
  check("only added function is historical validator",same(Object.keys(am).filter(k=>!Object.hasOwn(bm,k)),["validate_prior378"]));
  for(const name of Object.keys(bm))if(!changed.has(name))check("literal unchanged function "+name,am[name]===bm[name]);
  for(const key of ["counts","runtime","limits","native_group_caps","allowed_axioms","exporter_limits","foundation","foundation_context","foundation_authority","helpers","paths","dependency_closure","output_contract","infrastructure"])check("literal scope "+key,same(s[key],old[key]));
  check("strict1/2 to1/8 to4/11",s.counts.retained_parent_objects===1&&s.counts.retained_parent_context_files===2&&s.counts.initial_context_objects===1&&s.counts.initial_context_files===8&&s.counts.final_context_objects===4&&s.counts.final_context_files===11);
  check("three modules/six endpoints/27args/nine stages",s.counts.fresh_modules===3&&s.counts.new_full_endpoints===6&&s.counts.explicit_arguments===27&&s.counts.native_stages===9&&s.counts.source_compiles===3&&s.counts.same_object_replays===3&&s.counts.full_audit_files===3);
  check("native67 complete export unchanged",s.exporter_limits.raw_export_max_files===67&&s.output_contract.success_raw_members===67&&9*6+2*5+3===67);
  check("prior1/154wall/141CPU exact",same(s.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141}));
  check("strict1200/8GiB/j1/audit60/cleanup3 unchanged",same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3&&s.limits.default_stack_unchanged===true&&s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800);
  const remaining=[
    "    def remaining(self):",
    "        wall, cpu = super().remaining()",
    '        caps = self.scope["native_group_caps"]',
    '        prior = self.scope["prior_native_costs"]',
    '        wall = min(wall, caps["wall_seconds"] - prior["wall_seconds"]',
    '                   - (self.limits["overall_wall_seconds"] - wall))',
    '        cpu = min(cpu, caps["cpu_seconds"] - prior["cpu_seconds"]',
    '                  - (self.limits["overall_cpu_seconds"] - cpu))',
    '        require(wall > 0, "Ancestry3 cumulative wall budget exhausted")',
    '        require(cpu >= 1, "Ancestry3 cumulative CPU budget exhausted")',
    "        return wall, cpu"
  ].join("\n");
  check("exact prior debit in virtual remaining method",am.remaining===remaining);
  check("reported prior/current costs separated",am.measured_costs.includes('"prior_wall_seconds": self.scope["prior_native_costs"]["wall_seconds"]')&&am.measured_costs.includes('"prior_cpu_seconds": self.scope["prior_native_costs"]["cpu_seconds"]')&&am.measured_costs.includes('"current_wall_seconds": time.monotonic() - self.started')&&am.measured_costs.includes('"current_measured_child_cpu_seconds": cpu'));
  const engine=body(c.runtime,"helpers/standalone_gate.py"),exporter=body(c.runtime,"helpers/export_stage_bytes.py");
  check("literal strict stage and exporter helpers",engine.record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&exporter.record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  check("all inherited stage/process paths call overridden remaining",engine.body.includes("def process(self, name, command, stage_limit):\n        wall, cpu = self.remaining()")&&engine.body.includes("def stage(self, number, kind, row, classification):\n        self.remaining()"));
  check("strict native flags inherited",['"-j1"','"-DautoImplicit=false"','"-DElab.async=false"','"-DwarningAsError=true"'].every(x=>engine.body.includes(x)));
  check("success has final cumulative guard",am.run.includes('self.remaining()\n        self.status = "ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED"'));
  check("nine strict stages and complete axiom equality preserved",am.run.includes('for kind in ("compile", "replay", "audit"):')&&am.run.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")')&&am.run.includes('require(observations["compile"] == observations["audit"]'));
  check("both terminal statuses preserve prior history",am.run.includes('"prior_native_history": self.scope["retry_history"]')&&am.close_receipt.includes('"prior_native_history": self.scope["retry_history"]'));
  check("history validated before preparation/native",am.prepare.indexOf("validate_prior378(s, authorities, historical_handoff, handoff)")>=0&&am.prepare.indexOf("validate_prior378(s, authorities, historical_handoff, handoff)")<am.prepare.indexOf("expected_inputs =")&&am.run.indexOf("self.prepare()")<am.run.indexOf('self.observed_compiler("before-native")'));
  check("failed logical attempt separated from unattempted bytes",same(s.targets.map(r=>r.prior_native_attempts),[1,0,0])&&same(s.source_control.selected_source_native_attempts,[0,0,0])&&s.targets.every(r=>r.source_native_acceptance===null));
  check("no accepted dependency reruns",s.accepted_prefix_native_runs===0&&s.provider_requests_by_component===0&&s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.accepted_dependency_audits===0);
  check("future scope authority NULL",s.future_current_execution===null&&s.future_carrier_authority===null&&s.future_foundation_copy===null);
  const nullKeys=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"];
  check("fourteen current binding fields NULL",nullKeys.every(k=>binding[k]===null));
  check("inactive explicit state and prior1",binding.state==="INACTIVE_SOURCE_ONLY_REPAIRED_RETRY378_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&binding.current_native_prior_attempts===1);
  check("future binding and copy require prior1",am.check_binding.includes('binding["current_native_prior_attempts"] == 1')&&am.prepare.includes('copy["current_native_prior_attempts"] == s["prior_native_costs"]["attempts"]'));
  check("inactive pins current selected source/scope",same(pin(binding.controller_record),pin(file.record))&&same(pin(binding.scope_record),pin(sf.record)));
  return {controller:a,scope:s,oldScope:old,files:{controller:file.record,scope:sf.record,inactive:bf.record}};
}


function reviewCritical378TargetJoins(c,R,A,S) {
 const {check,same,pin,unique}=S,s=R.scope,old=R.oldScope,pool=c.inverse.pool;
 const read=path=>{const row=c.runtime.find(r=>r.path===path);return pool[row.body_ref];};
 check("unchanged historical handoff pin",read("authority/ancestry3-handoff.original.json").record.computed_git_blob==="d5417634eabe94c0a7ed151a0684a4ecfee989b8");
 for(let i=0;i<3;i++){
   const row=s.targets[i],before=old.targets[i],selected=A.selected.modules[i],historical=A.historical.modules[i],src=read(row.source.path),audit=read(row.audit.path);
   for(const key of ["module","audit","context_source","context_object","context_audit","imports","endpoints","source_axiom_endpoints","source_print_names","source_axiom_query_status","audit_axiom_endpoints","full_statements","supplemental_statements","audit_examples","audit_example_arities","primary_explicit_arguments","supplemental_explicit_arguments","audit_explicit_arguments","classification"])check("target"+i+" literal "+key,same(row[key],before[key]));
   check("target"+i+" exact selected source identities",same(pin(row.source),pin(src.record))&&same(pin(row),pin(src.record)));
   check("target"+i+" exact derived handoff source/audit",selected.source.raw===src.body&&selected.imported_audit.raw===audit.body);
   check("target"+i+" historical endpoint/audit preserved",same(selected.endpoints,historical.endpoints)&&same(selected.imported_audit,historical.imported_audit));
   check("target"+i+" literal source import closure",same([...src.body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),row.imports));
   for(const t of row.full_statements){
     check("full public type "+t.endpoint,unique(src.body,t.public_header+" := by"));
     check("full literal audit "+t.endpoint,unique(audit.body,t.full_block)&&unique(audit.body,t.full_call));
     check("full argument list "+t.endpoint,t.argument_names.length===t.explicit_arguments);
   }
   const fixed=s.fixed_input_files.filter(x=>x.path===row.source.path||x.path===row.audit.path);
   check("target"+i+" complete fixed-input pins",fixed.length===2&&fixed.every(x=>same(pin(x),pin(x.path===row.source.path?src.record:audit.record))));
 }
 check("first selected b2ed/second9cee/third literal",s.targets[0].git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&s.targets[1].git_blob==="9cee5f34b621bf38ed279e395b10b9eaa441e5e6"&&s.targets[2].git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e");
 check("all full27 retained",same(s.targets.map(r=>r.full_statements.map(t=>t.explicit_arguments)),[[6,6],[5,5,0],[5]])&&s.targets.flatMap(r=>r.full_statements).reduce((n,t)=>n+t.explicit_arguments,0)===27);
}
function verifyCritical378ComponentIndependentSource(input,U){
 const S=Critical378SourceReviewTools(U),M=Critical378ScalarReview(),M2=Critical378SecondScalarReview(M);
 const c=JSON.parse(S.record("complete component input",input.component_input)),q=JSON.parse(S.record("complete second repair input",input.second_input));
 const first=JSON.parse(S.record("completed independent first source checks",input.first_checks));
 S.record("complete first source input",input.first_input);S.record("first independent executable",input.first_verifier);
 const index=JSON.parse(S.record("author final component index",input.component_index));
 S.check("author final index selects complete input",index.complete_input.computed_git_blob===input.component_input.record.computed_git_blob);
 S.check("reuse independent321 without authored gates",first.status==="PASS_SOURCE_ONLY_NATIVE_UNVERIFIED"&&first.checks===321&&first.failed_count===0&&first.rows.every(r=>r.pass));
 S.check("first source/audit remain fixed",first.selected_source.computed_git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&first.unchanged_audit.computed_git_blob==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0");
 const inverse=reviewCritical378WholeInverse(c,S),runtime=reviewCritical378Runtime(c,S),authority=reviewCritical378Authority(c,runtime.scope,runtime.controller,S,U);
 reviewCritical378TargetJoins(c,runtime,authority,S);
 const second=reviewCritical378Second(q,S,M2);
 const failed=S.rows.filter(r=>!r.pass);
 return {
  schema:"p196-critical378-repairs-component-independent-source-checks-v1",
  status:failed.length?"FAILED_SOURCE_CHECKS":"PASS_SOURCE_ONLY_NATIVE_PENDING",
  current_checks:S.rows.length,retained_first_checks:321,total_source_checks:S.rows.length+321,failed_count:failed.length,
  rows:S.rows,second_scalar_results:second.math,component_inverse:inverse,second_proof_inverse:second.inverse,selected:runtime.files,
  historical_costs:{original_attempt_record:authority.attempt_record,original_wall_lexeme:authority.wall_lexeme,original_child_CPU_lexeme:authority.cpu_lexeme,charged_prior:authority.charged_prior,max_new_wall:1046,max_new_CPU:1059},
  qualifications:["Neither repaired source has native compilation or memory acceptance.","The second module was not reached in actual378; its scalar patch is preventative.","The first repair's metadata uses process_* labels for group-cost tokens. Genuine originals distinguish attempt group wall153.95206555099998 from failed-process elapsed140.311872021; the selected runtime uses the genuine attempt costs.","Future outer binding and Foundation-copy originals must both record current_native_prior_attempts=1; no current execution is bound."],
  operations:{authored_source_gate_reruns:0,historical_actual_review_reruns:0,Lean_native:0,provider_original_requests:0,archive_requests:0,ref_mutations:0}
 };
}