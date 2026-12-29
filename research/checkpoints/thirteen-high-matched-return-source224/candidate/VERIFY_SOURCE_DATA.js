function inspectThirteenHighMatchedCandidate(files,H,priorByLabel={}) {
  const checks=[];
  function check(label,actual,expected){if(Object.prototype.hasOwnProperty.call(priorByLabel,label)){const held=priorByLabel[label];if(held.pass!==true)throw Error("retained observation not passing");checks.push({...held,reused_from_pre_physical_candidate:true});return;}const pass=JSON.stringify(actual)===JSON.stringify(expected);checks.push({label,pass,actual:JSON.stringify(actual)?.length>600?{whole_serialized_value:H.fingerprint(JSON.stringify(actual))}:actual,expected:JSON.stringify(expected)?.length>600?{whole_serialized_value:H.fingerprint(JSON.stringify(expected))}:expected});if(!pass)throw Object.assign(Error(label),{checks});}
  function lex(text){
    const out=[];let at=0,line=0;
    const pattern=/^(?::=|→|≤|≥|≠|∧|∨|∀|∃|[()=:,<+*/%>-]|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/;
    while(at<text.length){
      if(/\s/.test(text[at])){if(text[at]==="\n")line++;at++;continue;}
      const m=text.slice(at).match(pattern);if(!m)throw Error("unsupported contract token "+text.slice(at,at+30));
      out.push({v:m[0],line});at+=m[0].length;
    }return out;
  }
  const priorities={"→":25,"∨":30,"∧":35,"=":50,"≠":50,"<":50,"≤":50,">":50,"≥":50,"+":65,"-":65,"*":70,"/":70,"%":70};
  class Parser {
    constructor(tokens){this.t=tokens;this.i=0;}
    peek(){return this.t[this.i]?.v;}
    take(v){const x=this.t[this.i++];if(v!==undefined&&x?.v!==v)throw Error("contract parse expected "+v+" got "+x?.v);return x;}
    starts(){const v=this.peek();return v==="("||v==="let"||/^[A-Za-z_0-9]/.test(v||"");}
    atom(){
      const v=this.peek();
      if(v==="("){this.take();const a=this.expr(0);this.take(")");return a;}
      if(v==="∀"||v==="∃"){this.take();const names=[];while(this.peek()!==","){const x=this.take().v;if(!/^[A-Za-z_]/.test(x))throw Error("untyped binder only");names.push(x);}this.take(",");return {k:"quant",q:v,names,body:this.expr(0)};}
      if(v==="let"){this.take();const name=this.take().v;this.take(":=");const line=this.t[this.i]?.line;const begin=this.i;while(this.i<this.t.length&&this.t[this.i].line===line)this.i++;const p=new Parser(this.t.slice(begin,this.i));const value=p.expr(0);if(p.i!==p.t.length)throw Error("let line residual");return {k:"let",name,value,body:this.expr(0)};}
      if(!/^[A-Za-z_0-9]/.test(v||""))throw Error("invalid atom "+v);return {k:"atom",v:this.take().v};
    }
    expr(min){let left=this.atom();while(this.i<this.t.length){if(this.starts()&&90>=min){const arg=this.atom();left={k:"app",f:left,arg};continue;}const op=this.peek(),p=priorities[op];if(p===undefined||p<min)break;this.take();const right=this.expr(p+(["→","∨","∧"].includes(op)?0:1));left={k:"op",op,left,right};}return left;}
  }
  function parse(text){const p=new Parser(lex(text));const a=p.expr(0);if(p.i!==p.t.length)throw Error("residual contract "+p.peek());return a;}
  function block(source,name,kind){
    const re=new RegExp("^(?:private )?"+kind+" "+name+"\\b","m");const m=re.exec(source);if(!m)throw Error("missing "+kind+" "+name);
    const tail=source.slice(m.index);const next=/\n(?:(?:private )?(?:theorem|def) |#check |#print |end )/.exec(tail);return tail.slice(0,next?next.index:undefined).trim();
  }
  function signature(source,name,kind){
    const text=block(source,name,kind);const nameEnd=text.indexOf(name)+name.length;let p=nameEnd;const groups=[];
    while(true){while(/\s/.test(text[p]||""))p++;if(text[p]!=="(")break;const begin=++p;let depth=1;while(depth){if(text[p]==="(")depth++;if(text[p]===")")depth--;p++;if(p>text.length)throw Error("unterminated binder");}const group=text.slice(begin,p-1);let d=0,colon=-1;for(let j=0;j<group.length;j++){if(group[j]==="(")d++;if(group[j]===")")d--;if(group[j]===":"&&d===0){colon=j;break;}}if(colon<0)throw Error("typed header binder");const names=group.slice(0,colon).trim().split(/\s+/);groups.push({names,type:group.slice(colon+1).trim()});}
    while(/\s/.test(text[p]||""))p++;if(text[p++]!==":")throw Error("result colon");const start=p;let depth=0;for(;p<text.length-1;p++){if(text[p]==="(")depth++;if(text[p]===")")depth--;if(depth===0&&text.slice(p,p+2)===":="&&(kind==="def"||/^\s*by\b/.test(text.slice(p+2))||/^[ \t]*\r?\n/.test(text.slice(p+2))))break;}if(p>=text.length-1)throw Error("proof separator");
    return {name,groups,result:text.slice(start,p).trim(),body:text.slice(p+2).trim(),full:text};
  }
  const defs={};
  for(const [source,names]of[
    [files.current_source,["HighMatchedLowElevenFrame","HighMatchedFirstExitRows","HighMatchedLowElevenFirstExit","HighMatchedPositiveContinuation","HighMatchedLowElevenReturn","HighMatchedSelectedPhysicalRows","HighMatchedLowElevenPhysicalReturn"]],
    [files.parent_source,["FifteenThirteenMatchedAdvance"]],
    [files.entry_source,["FifteenNineEntry"]],
    [files.nine_ports_source,["Matched"]],
    [files.ancestor_source,["LowerMismatch","UpperMismatch"]],
    [files.head_ten_source,["HeadTenTransient","HeadTenTransientStep","HeadTenPositiveExit","HeadTenPositiveFirstExit"]]
  ])for(const name of names){const s=signature(source,name,"def");check("definition "+name+" returns Prop",s.result,"Prop");defs[name]={params:s.groups.flatMap(x=>x.names),body:parse(s.body)};}
  function normalized(text){
    let fresh=0;
    function go(node,env){
      if(node.k==="atom")return env[node.v]||node;
      if(node.k==="bound")return node;
      if(node.k==="let"){const value=go(node.value,env);return go(node.body,{...env,[node.name]:value});}
      if(node.k==="quant"){const next={...env};const ids=node.names.map(n=>{const id=fresh++;next[n]={k:"bound",id};return id;});return {k:"quant",q:node.q,ids,body:go(node.body,next)};}
      if(node.k==="op")return {k:"op",op:node.op,left:go(node.left,env),right:go(node.right,env)};
      if(node.k==="app"){const args=[];let f=node;while(f.k==="app"){args.unshift(f.arg);f=f.f;}const def=f.k==="atom"?defs[f.v]:undefined;if(def){if(args.length!==def.params.length)throw Error("partial predicate application "+f.v);const actual=args.map(a=>go(a,env));const denv={};def.params.forEach((p,i)=>denv[p]=actual[i]);return go(def.body,denv);}return {k:"app",f:go(node.f,env),arg:go(node.arg,env)};}
      throw Error("unknown node");
    }
    return go(parse(text),{});
  }
  check("sole project import",files.current_source.match(/^import .+$/gm),["import OneEightLow111FifteenThirteenMatchedAdvance"]);
  check("audit sole project import",files.current_audit.match(/^import .+$/gm),["import OneEightLow111ThirteenHighMatchedReturn"]);
  check("source draft status",files.current_source.includes("SOURCE_ONLY_UNCOMPILED"),true);
  check("no admitted-source assertion",files.current_source.includes("SOURCE_THREE_PASS"),false);
  check("no proof holes or axiom commands",/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra|strong_induction_on)\b/.test(files.current_source),false);
  const pairs=[
    ["same_high_matched_low_eleven_finite_return",13],
    ["same_fifteen_nine_next_thirteen_finite_positive_return",18]
  ];const contracts=[];
  for(const [name,arity]of pairs){
    const a=signature(files.current_source,name,"theorem"),b=signature(files.current_audit,"literal_"+name,"theorem");
    check(name+" source arity",a.groups.flatMap(x=>x.names).length,arity);
    check(name+" literal arity",b.groups.flatMap(x=>x.names).length,arity);
    check(name+" binder group names",a.groups.map(x=>x.names),b.groups.map(x=>x.names));
    for(let j=0;j<a.groups.length;j++)check(name+" whole input group "+j,normalized(a.groups[j].type),normalized(b.groups[j].type));
    check(name+" whole result expansion",normalized(a.result),normalized(b.result));
    check(name+" direct fully applied audit proof",b.body.replace(/\s+/g," ").trim(),[name,...a.groups.flatMap(x=>x.names)].join(" "));
    contracts.push({name,arity,source_header:H.fingerprint(a.full.slice(0,a.full.indexOf(":="))),literal_header:H.fingerprint(b.full.slice(0,b.full.lastIndexOf(":="))),source_result:a.result,literal_result:b.result,complete_expansion_pass:true});
  }
  const old=signature(files.parent_source,"same_fifteen_nine_next_thirteen_matched_advance","theorem");
  const now=signature(files.current_source,pairs[1][0],"theorem");
  check("original18 exact source telescope",now.groups,old.groups);
  check("whole original18 named result is first conjunct",now.result,"FifteenThirteenMatchedAdvance P U W L i ∧\n      HighMatchedLowElevenPhysicalReturn P U W L (i+2)");
  const oldAudit=signature(files.parent_audit,"literal_same_fifteen_nine_next_thirteen_matched_advance","theorem");
  const nowAudit=signature(files.current_audit,"literal_"+pairs[1][0],"theorem");
  check("original18 exact literal telescope",nowAudit.groups,oldAudit.groups);
  check("whole original18 literal result retained without mutation",nowAudit.result.startsWith("("+oldAudit.result+") ∧"),true);
  for(const name of["row_bit","row_high","row_low","row_ng","room_after_nonhead"])check("exact checked utility copy "+name,block(files.current_source,name,"theorem"),block(files.parent_source,name,"theorem"));
  check("source query inventory",files.current_source.match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check "+n,"#print axioms "+n]));
  check("audit query inventory",files.current_audit.match(/^#(?:check|print axioms) .+$/gm),pairs.flatMap(([n])=>["#check literal_"+n,"#print axioms literal_"+n]));
  check("literal audit has no named phase predicates",/\b(?:HighMatchedLowElevenFrame|HighMatchedFirstExitRows|HighMatchedLowElevenFirstExit|HighMatchedPositiveContinuation|HighMatchedLowElevenReturn|HighMatchedSelectedPhysicalRows|HighMatchedLowElevenPhysicalReturn|FifteenThirteenMatchedAdvance|FifteenNineEntry|Matched|LowerMismatch|UpperMismatch|HeadTenTransient|HeadTenTransientStep|HeadTenPositiveExit|HeadTenPositiveFirstExit)\b/.test(files.current_audit),false);
  check("strong recursion exact accepted API",files.current_source.includes("induction fuel using Nat.strongRecOn with\n    | ind fuel ih =>"),true);
  check("strict remaining-width decrease",files.current_source.includes("have smaller : W-(j+1)<fuel := by omega"),true);
  check("same selected endpoint retained in recursive branch",files.current_source.includes("⟨finish,previousBase,by omega,finishInside,previousLower,\n          previousUpper,previousMatched,?_,lowU,lowT,exitRows⟩"),true);
  check("accepted transient export reused in all three branches",(files.current_source.match(/same_head_ten_transient_finite_positive_exit/g)||[]).length,3);
  check("accepted original18 call appears once in proof",(files.current_source.match(/have parent := same_fifteen_nine_next_thirteen_matched_advance/g)||[]).length,1);
  check("no extra future assumption in new generic",pairs[0]&&/FutureBoundary|CanonicalNineFuture|Admissible L \(nextColumns \(nextColumns/.test(signature(files.current_source,pairs[0][0],"theorem").full),false);
  check("current public13 theorem whole body unchanged",block(files.current_source,pairs[0][0],"theorem"),block(files.pre_physical_source,pairs[0][0],"theorem"));
  check("whole strong induction unchanged",block(files.current_source,"high_matched_low_eleven_first_exit","theorem"),block(files.pre_physical_source,"high_matched_low_eleven_first_exit","theorem"));
  check("whole high-state transition unchanged",block(files.current_source,"high_matched_low_eleven_step","theorem"),block(files.pre_physical_source,"high_matched_low_eleven_step","theorem"));
  check("selected physical rows use same finish and derived low bits",files.current_source.includes("have selectedRows := selected_physical_rows U L finish hU hT hR\n    (by omega) hcU hcT hcR selectedLowU selectedLowT"),true);
  check("selected rows appended inside SAME finish tuple",files.current_source.includes("previousMatched,states,selectedLowU,selectedLowT,exitRows,continuation,selectedRows⟩"),true);
  check("physical predicate retains actual R bit rather than a fixed value",files.current_source.includes("Q finish=(R finish+carry R finish)%10+\n      (R finish+carry R (L-(finish+1)))%10"),true);
  return {schema:"p196-q13-high-matched-author-data-v1",status:"PASS_SOURCE_ONLY_NOT_NATIVE",checks,check_count:checks.length,contracts,definitions:Object.fromEntries(Object.entries(defs).map(([n,d])=>[n,{arity:d.params.length,params:d.params}])),native_runs:0,old_source_suites:0,enumeration_runs:0};
}
