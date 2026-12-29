function inspectG11Three(I,H) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const B=k=>I.bodies[k].body,raw=B("raw"),actual=B("actual"),audit=B("actual_audit");
 function header(s,n){const st=s.indexOf("theorem "+n);if(st<0)throw Error("missing "+n);const a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(b<0)throw Error("proof");return s.slice(a,b);}
 function splitType(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]===":"&&d===0)return{params:s.slice(0,i).trimEnd(),result:s.slice(i+1)};}throw Error("separator");}
 function arity(s){const p=splitType(s).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0){const inner=p.slice(st,i),q=inner.indexOf(":");if(q<0)throw Error("binder");n+=inner.slice(0,q).trim().split(/\s+/).length;}}}return n;}
 function proof(s,n){const h=header(s,n),st=s.indexOf("theorem "+n)+("theorem "+n).length+h.length+" := by\n".length;const rest=s.slice(st),e=rest.search(/\n(?:private theorem |theorem |#print axioms|end )/);return e<0?rest:rest.slice(0,e);}
 ck("all_exact_input_hashes",Object.values(I.bodies).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.sha256===x.identity.sha256&&h.bytes===x.identity.bytes;}),"Whole exact UTF-8 bodies.");
 for(const h of I.raw_headers){
  ck("raw_header_"+h.name,header(raw,h.name)===h.header&&arity(h.header)===h.count,{observed:arity(h.header),expected:h.count});
  ck("raw_audit_"+h.name,B("raw_audit").includes("example"+h.header+" := by\n  exact "+h.name+" "+h.args),"Complete imported expected type.");
 }
 const n="actual196000_terminal100_eleven_three_excluded", ah=header(actual,n),at=splitType(ah),ph=splitType(header(B("parent_actual"),"actual196000_terminal100_eleven_two_excluded"));
 ck("actual_original23",arity(ah)===23&&at.params===I.parameters23&&ph.params===I.parameters23,"Original23 argument sequence.");
 ck("entire_original_named_parent",ph.result.trim()===I.old_result.trim()&&at.result==="\n    ("+I.old_result+") ∧\n    "+I.new_conclusion,{parent_characters:I.old_result.length});
 ck("expanded_parent_preserved",I.actual_expanded_header===I.parameters23+" :\n    ("+I.old_expanded_result+") ∧\n    "+I.new_conclusion&&B("parent_audit").includes(I.old_expanded_result),"Whole expanded prior result.");
 ck("actual_named_audit",audit.includes("example"+ah+" := by\n"),"Complete named23 type.");
 ck("actual_expanded_audit",audit.includes("example"+I.actual_expanded_header+" := by\n"),"Complete expanded23 type.");
 ck("public_solver0",I.raw_headers.every(h=>!proof(raw,h.name).match(/\bomega\b|\bby_contra\b/))&&!proof(actual,n).match(/\bomega\b|\bby_contra\b/),"Only small private arithmetic suppliers use omega.");
 ck("no_unjustified_terms",[raw,actual,B("raw_audit"),audit].every(s=>!s.match(/\b(sorry|admit)\b|^\s*axiom\s/m)),"No placeholder or axiom declaration.");
 ck("same_prior23_call",actual.includes("actual196000_terminal100_eleven_two_excluded\n    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal"),"Unchanged supplied parameters.");
 ck("same_strongest_tuple",actual.includes("⟨a, K, e, J, b, H, hWitness, hIncoming⟩ := hOld.1.1.1.2")&&actual.includes("(hWitness.2 hCase).1"),"Original chosen canonical ancestors.");
 ck("retained_lower_reused",actual.includes("hTenThree (hOld.2 hEleven).1")&&!raw.includes("growing_output_bounds"),"Existing U4=12 -> U5>=8 is consumed, not reproved.");
 ck("old_physical_result_retained",raw.includes("have hSaved := hF")&&raw.includes("exact ⟨hSaved, hU4, hSixth⟩"),"Entire TenElevenFifthResult first conjunct.");
 ck("same_original_U_G_map",actual.includes("hParents.1.2.1 5 h5W")&&actual.includes("(iterPairs u L 3).2 5 = columnSum g W 5")&&actual.includes("hcU0, hcV0, hcR0"),"Exact three nongrowing steps.");
 ck("same_original_terminal_map",actual.includes("hPrevious.2.1.2.2.1 i hi")&&actual.includes("(hMapD 5 h5Z) (hMapD 6 h6Z)")&&actual.includes("hERaw, hBRaw, if_true"),"Same G/E/B/D and100 modes.");
 ck("global_D5_D6_derived",actual.includes("(hOld.1.2.2.1 5 h5Z) (hOld.1.2.2.1 6 h6Z)")&&!at.params.includes("columnSum d Z 5")&&!at.params.includes("columnSum d Z 6"),"No new low coefficient premise.");
 ck("original_widths_explicit",actual.includes("hL10 : 10 ≤ L := (hIncoming hCase).2.1.2.2.2")&&actual.includes("hWL : W = L := hParents.1.1")&&actual.includes("hZW : Z = W + 1 := hPrevious.2.1.2.1"),"Active indices5/6 follow from old widths.");
 ck("old_global_scalar_branch",raw.includes("hScalars.2.2.2.2.2.2.1 (Or.inl hG4)")&&raw.includes("hE4 : e 4 = 5")&&raw.includes("hB4 : b 4 = 10 + carry e (N - 4)"),"Existing G4=3/12 branch, same E/B.");
 ck("terminal_reflected_index_alignment",raw.includes("next_sub_six (N : Nat) : N + 1 - 6 = N - 5")&&raw.includes("hEReverse6 : 0 = (e 6 + carry e (N - 6)) / 10")&&raw.includes("hBReverse6 : 0 = (b 6 + carry b (N - 6)) / 10"),"E/B width isN+1; reverse6 isN-5 and reverse7 isN-6.");
 ck("existing_bit_supplier",I.bodies.bit_supplier.identity.git_blob==="e1d465fea6c200aff712f8459d71cd8beddb75c7"&&raw.includes("open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar")&&!raw.includes("theorem bit_cases"),"Uses public bit_cases.");
 ck("audit_namespace_scope",["Earlier000TenElevenFifth","Earlier000TenElevenAncestorFifth","Earlier000TenElevenGrowingAncestorFifth","TerminalElevenGlobalFifth","Earlier000Terminal100ElevenThreeExcluded"].every(x=>audit.includes("open P196.Direct196Nongrowth."+x)),"Required defining namespaces present.");
 ck("actual_append_only",I.new_conclusion==="(columnSum g W 3 = 11 → columnSum g W 4 ≠ 3)","No global P196 closure or new premise.");
 const fifth=[];for(let a=0;a<=18;a++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const b=2*a+1+x-20,c=2*b+y;if(b>=0&&c>=0&&23===2*c+1+z)fifth.push({a,b,c,x,y,z});}
 ck("new_fifth_three_scalar_selection",JSON.stringify(fifth)===JSON.stringify([{a:12,b:5,c:11,x:0,y:1,z:0}]),fifth);
 const sixth=[];for(let a=8;a<=18;a++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){if(Math.floor((a+x)/10)!==0)continue;const b=(a+1)%10+(a+x)%10;if(Math.floor((b+y)/10)!==1)continue;const c=b%10+(b+y)%10;if(Math.floor((c+z)/10)!==0)continue;const g=(c+1)%10+(c+z)%10;sixth.push({a,b,c,g,x,y,z});}
 ck("new_sixth_three_unique_state",JSON.stringify(sixth)===JSON.stringify([{a:9,b:9,c:9,g:9,x:0,y:1,z:0}]),sixth);
 const terminal=[];for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const a=Math.floor((9+x)/10),e=9+(3+a)%10,b=e%10+(e+y)%10,d=(b+1)%10+(b+z)%10;if(d<=9)terminal.push({a,x,y,z,e,b,d});}
 ck("new_low_D5_unique_state",JSON.stringify(terminal)===JSON.stringify([{a:0,x:0,y:0,z:0,e:12,b:4,d:9}]),terminal);
 const seventh=[];for(let a=0;a<=18;a++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const e=a%10+9;if(Math.floor((e+y)/10)!==0)continue;const b=(e+1)%10+(e+y)%10;if(Math.floor((b+z)/10)!==0)continue;seventh.push({a,e,b,y,z,d:b%10+(b+z)%10});}
 ck("new_delayed_nine_D6_contradiction",seventh.length===2&&seventh.every(x=>x.e===9&&x.b===9&&x.y===0&&x.z===0&&x.d===18),{states:seventh,qualification:"Finite supplemental data; the Lean helper proves the unrestricted Nat statement. This weaker final helper does not assertG6=0."});
 ck("no_native_or_provider_repetition",I.native_calls===0&&I.lean_parser_calls===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.ref_mutations===0,"Source/API/data check only.");
 return{schema:"p196.g11-three-sixth-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),new_arithmetic_evidence:{fifth,sixth,terminal,seventh},native_calls:0,lean_parser_calls:0};
}
