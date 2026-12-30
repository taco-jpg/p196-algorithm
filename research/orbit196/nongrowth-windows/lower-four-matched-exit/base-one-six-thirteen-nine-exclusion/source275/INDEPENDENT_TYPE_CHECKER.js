function review275Types(i,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,v)=>checks.push({label,pass:!!v});
 const text=i.types.reader.raw_text,R=new Function(text+";return makeTypeReader;")()();
 eq("Exact retained lexical type reader",H.fingerprint(text),i.types.reader.pin);
 eq("Reader known whole-code identity",i.types.reader.pin.git_blob_sha1,"4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
 const origins={Admissible:"admissible",LowerMismatch:"phase",UpperMismatch:"phase",LowerFourMatchedExit:"source242",BaseOneElevenNineContinuation:"source260",BaseOneMatchedOneNextPorts:"source261",BaseOneFifteenNextPorts:"source264",SixTwelveThirteenNextPorts:"parent"},defs={};
 for(const [name,key]of Object.entries(origins)){
   const actual=R.defFrom(i[key],name),supplied=i.types.definitions[name];
   eq("Definition parameters "+name,actual.params,supplied.params);
   eq("Definition AST "+name,R.normalizer({})(actual.ast),R.normalizer({})(supplied.ast));
   eq("Supplied raw definition parses "+name,R.normalizer({})(R.parse(supplied.raw.body)),R.normalizer({})(actual.ast));
   defs[name]=actual;
 }
 defs.Matched={params:i.retained_matched.params,ast:R.parse(i.retained_matched.expression)};
 eq("Matched parameters from retained accepted literal",defs.Matched.params,i.types.definitions.Matched.params);
 eq("Matched AST from retained accepted literal",R.normalizer({})(defs.Matched.ast),R.normalizer({})(i.types.definitions.Matched.ast));
 eq("Matched exact accepted literal provenance",i.retained_matched.origin.git_blob_sha1,"471c469404e9d3a19ef0bff90d531942cfd51cb3");
 eq("Nine definition-map entries",Object.keys(defs).length,9);
 const name="same_selected_base_one_six_thirteen_excludes_nine",pn="same_selected_base_one_six_twelve_thirteen_next_ports";
 const s=R.declaration(i.source,name),a=R.declaration(i.audit,name+"_literal"),p=R.declaration(i.parent,pn),cp=R.declaration(i.current_parent,pn);
 const plain=R.normalizer({}),norm=R.normalizer(defs);
 eq("Original source and literal22 counts",[s.groups.length,a.groups.length,p.groups.length],[22,22,22]);
 for(let j=0;j<s.groups.length;j++){
   eq("Same original public input name "+j,s.groups[j].name,p.groups[j].name);
   eq("Same original public input type "+j,plain(s.groups[j].ast),plain(p.groups[j].ast));
   eq("Full literal input name "+j,s.groups[j].name,a.groups[j].name);
   eq("Expanded full literal input type "+j,norm(s.groups[j].ast),plain(a.groups[j].ast));
 }
 eq("Current272repair parent header exact",p.header,cp.header);
 eq("Current272repair support definition exact",R.defFrom(i.parent,"SixTwelveThirteenNextPorts").raw.body,R.defFrom(i.current_parent,"SixTwelveThirteenNextPorts").raw.body);
 ok("Whole272 is first result conjunct",s.resultAst[0]==="op"&&s.resultAst[1]==="∧");
 eq("Whole272 exact result preserved",plain(s.resultAst[2]),plain(p.resultAst));
 eq("Entire full literal result equal",norm(s.resultAst),plain(a.resultAst));
 const expected="by exact same_selected_base_one_six_thirteen_excludes_nine P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit";
 eq("Literal exact22 positional application",a.body.replace(/\s+/g," ").trim(),expected);
 eq("Source two queries",i.source.split("\n").filter(x=>/^#/.test(x)),["#check "+name,"#print axioms "+name]);
 eq("Audit two queries",i.audit.split("\n").filter(x=>/^#/.test(x)),["#check "+name+"_literal","#print axioms "+name+"_literal"]);
 const reached=new Set();function visit(x){if(!Array.isArray(x))return;if(x[0]==="id"&&defs[x[1]]&&!reached.has(x[1])){reached.add(x[1]);visit(defs[x[1]].ast);}for(const y of x)if(Array.isArray(y))visit(y);}
 s.groups.forEach(x=>visit(x.ast));visit(s.resultAst);
 eq("Eight actual definition expansions",reached.size,8);eq("UpperMismatch not in literal expansion",reached.has("UpperMismatch"),false);
 eq("Reached definition names",Array.from(reached).sort(),i.types.reached.slice().sort());
 eq("Source exact pin",H.fingerprint(i.source),i.source_pin);eq("Whole literal exact pin",H.fingerprint(i.audit),i.audit_pin);
 const port=R.declaration(i.headten,"same_head_ten_upper_reflected_zero");
 eq("Actual accepted HeadTen13 inputs",port.groups.map(x=>x.name),["P","U","W","L","i","hP","hU","hLW","hGrowP","hPU","hP0","hi","upper"]);
 eq("Actual public HeadTen13 conclusion",plain(port.resultAst),plain(R.parse("carry U (L-(i+1))=0")));
 eq("Actual HeadTen13 room premise",port.groups.find(x=>x.name==="hi").type,"i<W");
 eq("HeadTen13 is public",/^theorem same_head_ten_upper_reflected_zero/m.test(i.headten),true);
 eq("HeadTen source matches actual admission",H.fingerprint(i.headten),i.headten_admission.source_binding);
 eq("HeadTen actual component status",i.headten_admission.status,"THREE_PASS_COMPONENT");
 return{schema:"p196-source275-genuine-current-full-literal-comparisons-v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,public_inputs:22,full_literal_inputs:22,definition_entries:9,reached:Array.from(reached),source_queries:2,audit_queries:2,expanded_result:H.fingerprint(JSON.stringify(norm(s.resultAst))),literal_result:H.fingerprint(JSON.stringify(plain(a.resultAst))),qualification:"Current whole types and actual supplier interface only; retained parent proofs, historical review suites and native providers were not executed."};
}
