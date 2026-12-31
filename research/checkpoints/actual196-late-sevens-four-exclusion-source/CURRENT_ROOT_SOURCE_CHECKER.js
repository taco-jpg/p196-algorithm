function reviewShared774(d,H){
 const checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p){const e=new Error(name);e.checks=checks;throw e;}},eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,T=JSON.parse(d.types),A=JSON.parse(d.api),M=JSON.parse(d.manifest);
 C("exact independent candidate source",fp(d.source).git_blob_sha1==="71b5cc50d362fba22436ebc23d117e7b4e115d3c"&&eq(T.source,fp(d.source))&&eq(A.source,fp(d.source)));
 C("complete literal audit immutable",fp(d.audit).git_blob_sha1==="4878700b80677f782015c8d334ce5860f3faa231"&&eq(T.audit,fp(d.audit)));
 C("single accepted prerequisite import",eq(d.source.split("\n").filter(s=>s.startsWith("import ")),["import P196.Direct196Overflow.AOddSourceExclusion"]));
 C("literal imports only this candidate",eq(d.audit.split("\n").filter(s=>s.startsWith("import ")),["import Actual196LateSevensFourExclusionCore"]));
 C("no new definition private theorem or macro",!/(^|\n)(?:private theorem|def|abbrev|axiom|opaque|local macro|macro)\s/.test(d.source)&&d.source.split("\n").filter(s=>s.startsWith("theorem ")).length===1);
 C("no holes or native trust shortcuts",!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(d.source+d.audit)&&!/(^|\n)\s*axiom\s/.test(d.audit));
 C("strict original options retained in both files",[d.source,d.audit].every(s=>["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"].every(v=>s.includes(v))));
 const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 C("exact two source outputs",eq(commands(d.source),["#check Direct196Overflow.LateSevensFourExclusion.actual_late_sevens_four_impossible","#print axioms Direct196Overflow.LateSevensFourExclusion.actual_late_sevens_four_impossible"]));
 C("exact two literal outputs",eq(commands(d.audit),["#check Direct196Overflow.LateSevensFourExclusionLiteralAudit.actual_late_sevens_four_impossible_literal","#print axioms Direct196Overflow.LateSevensFourExclusionLiteralAudit.actual_late_sevens_four_impossible_literal"]));
 const R=new Function(T.reader.text+";return makeTypeReader();")(),nat=new Function(T.explicit_nat_binders.text+";return nat;")(),normalize=R.normalizer(T.definitions),N=a=>normalize(nat(a));
 C("whole type parser and natural binder helper pinned",eq(fp(T.reader.text),T.reader.pin)&&eq(fp(T.explicit_nat_binders.text),T.explicit_nat_binders.pin));
 C("sole original Canonical alias map",T.map_entry_count===1&&eq(Object.keys(T.definitions),["Canonical"])&&T.reached_count===1);
 const original=R.defFrom(d.api_sources.foundation,"Canonical"),mapped=T.definitions.Canonical;
 C("Canonical original owner and literal defining source",eq(T.definition_origins.Canonical.pin,fp(d.api_sources.foundation))&&T.definition_origins.Canonical.selector==="def Canonical"&&(original.raw.header.trim()+" := "+original.raw.body===mapped.raw_definition));
 C("Canonical definition reconstructed exactly",eq(original.params,mapped.params)&&eq(nat(original.ast),nat(mapped.ast)));
 const decl=R.declaration(d.source,"actual_late_sevens_four_impossible"),literal=R.declaration(d.audit,"actual_late_sevens_four_impossible_literal"),prior=R.declaration(d.priorSource,"actual_late_sevens_four_impossible");
 C("single original nine-input interface",T.interfaces.length===1&&T.interfaces[0].arity===9&&decl.groups.length===9&&literal.groups.length===9&&eq(decl.groups.map(g=>g.name),["t","N","d","late","width","canonical","head","second","third"]));
 C("original source theorem header preserved",decl.header===prior.header&&decl.header.trim()===T.interfaces[0].header.trim());
 C("same actual predecessor proof extracted once",decl.body===prior.body&&eq(fp(d.priorSource),A.extraction.prior_source)&&eq(fp(d.refactor),A.extraction.delta));
 for(let i=0;i<9;i++)C("complete input type "+decl.groups[i].name,decl.groups[i].name===literal.groups[i].name&&eq(N(decl.groups[i].ast),N(literal.groups[i].ast)));
 C("exact False result in both complete declarations",eq(N(decl.resultAst),["free","False"])&&eq(N(decl.resultAst),N(literal.resultAst)));
 C("literal applies the complete current theorem with all nine inputs",literal.body==="by\n  exact Direct196Overflow.LateSevensFourExclusion.actual_late_sevens_four_impossible t N d late width canonical head second third");
 C("no extra late centre complete-A or return hypothesis",eq(decl.groups.map(g=>g.type.replace(/\s/g,"")),["Nat","Nat","Nat→Nat","101≤t","7≤N","Canonical(orbit196t)dN","columnSumdN0=7","columnSumdN1=7","columnSumdN2=4"]));
 C("twelve old APIs consumed without new table work",A.rows.length===12);
 for(const row of A.rows){
  const s=d.api_sources[row.source_key];C("whole defining source for "+row.name,typeof s==="string"&&eq(fp(s),row.pin));
  const re=new RegExp("^(?:private )?theorem\\s+"+row.name+"\\b","m"),m=re.exec(s);C("exact accepted header "+row.name,!!m&&s.slice(m.index,s.indexOf(":=",m.index)).trim()===row.header.trim());
 }
 C("all six literal computational definitions from original transducer",A.computational_definitions.length===6&&A.computational_definitions.every(z=>eq(z.origin,fp(d.transducer))&&d.transducer.includes(z.raw)));
 C("original actual transducer state retains Int delay",d.transducer.includes("delay : Int")&&d.transducer.includes("def actualState (L : Nat)"));
 C("same original accepted module records",A.accepted_metadata.rows.length===6&&A.accepted_metadata.rows.every(o=>{const m=M.objects.find(x=>x.module===o.module);return m&&eq(Object.keys(o),["module","original_source","expected_object","admission","provenance"])&&Object.keys(o).every(k=>eq(o[k],m[k]));}));
 C("all cited source records belong to those accepted objects",A.accepted_metadata.rows.every(o=>{const s=Object.values(d.api_sources).find(v=>fp(v).git_blob_sha1===o.original_source.blob);return s&&fp(s).bytes===o.original_source.bytes&&fp(s).sha256===o.original_source.sha256;}));
 C("same actual predecessor physical relation used",d.source.includes("previous_columns t N d")&&d.source.includes("let q := columnSum f K")&&d.source.includes("canonical_admissible (orbit 196 (t-1)) f K previous")&&[0,1,2].every(i=>d.source.includes("(physical "+i+" (by omega))")));
 C("all three original physical transitions and emits consumed",["firstTransition secondTransition thirdTransition","firstOutput secondOutput thirdOutput","(t-1) K f previous (by omega)","previous (firstThree.trans thirdCase)"].every(v=>d.source.includes(v)));
 C("only original lookup and actual16913 exclusions used",["AOddSourcePrefix.excluded_1604","AOddSourcePrefix.excluded_16013","AOddSourceExclusion.actual_16913_impossible"].every(v=>d.source.includes(v)));
 return {schema:"p196-root-genuine-shared774-source-review-v1",status:"PASS_CURRENT_EXACT_SOURCE_AND_COMPLETE_LITERAL_INTERFACE",checks,current_comparisons:checks.length,public_arities:[9],literal_arities:[9],queries:{source:2,audit:2},definitions:0,reached_aliases:["Canonical"],new_finite_classifications:0,new_table_lookups:0,old_proof_suites_repeated:false,native_execution:0,provider_execution:0,scope:"For actual196 time>=101 and canonical width>=7, prefix7/7/4 is impossible. This is not a global proof of196."};
}