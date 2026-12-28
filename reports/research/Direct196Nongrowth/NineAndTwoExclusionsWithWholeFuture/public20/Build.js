const {H,U}=new Function(input.utilities.raw+"return {H,U};")();
if(H.textPin(input.donor.raw).git_blob!==input.donor.pin.git_blob)throw Error("donor identity");
const source=input.donor.raw,target=input.target;
const names=[...source.matchAll(/^(?:private\s+)?(?:theorem|def)\s+([^\s(:]+)/gm)].map(m=>m[1]);
const decls=Object.fromEntries(names.map(n=>[n,U.decl(source,n)]));
const deps=Object.fromEntries(names.map(n=>[n,names.filter(x=>x!==n&&new RegExp("\\b"+U.esc(x)+"\\b").test(decls[n]))]));
const selected=new Set();function visit(n){if(selected.has(n))return;selected.add(n);deps[n].forEach(visit);}visit(target);
const closure=names.filter(n=>selected.has(n));
if(JSON.stringify(closure)!==JSON.stringify(input.expected_closure))throw Error("dependency closure changed");
const publicDecl=decls[target].replace(/^private theorem /,"theorem ");
const body=closure.map(n=>n===target?publicDecl:decls[n]).join("\n");
const outputSource=[
"import P196.Foundations.LychrelDigitSums","",
"/-! SOURCE_ONLY_UNCOMPILED. Literal public extraction of the previously reviewed",
"private20 in be01accbe83174dfacc5bf3f40b4413cc4b4ba1a. All mathematical",
"declarations and proof bodies are retained; only the selected private visibility",
"and enclosing module change. No new arithmetic or actual196 assertion. -/",
"set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000",
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",
"namespace "+input.module,"",body,
"#print axioms "+input.module+"."+target,
"end "+input.module,""
].join("\n");
const sig=U.signature(outputSource,target),fqn=input.module+"."+target;
const outputAudit=[
"import "+input.module,"set_option autoImplicit false","set_option Elab.async false",
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","",
"example"+sig.binderText+": "+sig.returnType+" := by",
"  exact "+fqn+" "+sig.names.join(" "),"",
"#print axioms "+fqn,""
].join("\n");
const closureRecords=closure.map(n=>({name:n,private:n!==target,dependencies:deps[n],original:H.textPin(decls[n]),selected:H.textPin(n===target?publicDecl:decls[n]),literal:n!==target?true:undefined}));
const inverse={schema:"p196-literal-private20-extraction-inverse-v1",donor:input.donor.pin,target,changes:[{declaration:target,find:"private theorem ",replace:"theorem ",count:1}],public_restores_exactly:publicDecl.replace(/^theorem /,"private theorem ")===decls[target],helpers_literal:closure.filter(n=>n!==target),closure:closureRecords,original_public_declaration:decls[target],selected_public_declaration:publicDecl};
const metadata={schema:"p196-literal-public-extraction-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,endpoint:target,source:H.textPin(outputSource),audit:H.textPin(outputAudit),public_arity:sig.names.length,arguments:sig.names,complete_type:sig.source_type,header:sig.header,return_type:sig.returnType,foundation:input.foundation,original:input.donor.pin,original_author:input.author_binding,original_peer:input.peer_binding,closure:closureRecords,native:{object:null,admission:null,execution:null,controller:null},old_arithmetic_replayed:false,actual24_edits:0};
return {source:outputSource,audit:outputAudit,metadata,inverse};
