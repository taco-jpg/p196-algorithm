function verifyCanonicalFifthPeer(I){
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


const checks=[];function ck(n,p,e={}){checks.push({name:n,pass:!!p,evidence:e});if(!p)throw Error(n);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
ck("Exact complete immutable peer input",git(JSON.stringify(I,null,2)+"\n")==="d14cdec4d8253b5075b02f42ed45776f5fb759da");
for(const [k,v] of Object.entries(I.files))ck("Whole Git identity "+k,git(v.body)===v.git_blob);
const s=I.files.source.body,p=I.files.parent.body,g=I.files.generic.body,a=JSON.parse(I.files.api.body),t=JSON.parse(I.files.types.body),v=JSON.parse(I.files.inverse.body),audit=I.files.audit.body,pa=JSON.parse(I.files.parentApi.body),gt=JSON.parse(I.files.genericTypes.body);
function header(s,n){const b=s.indexOf("theorem "+n+"\n"),e=s.indexOf(" := by",b);if(b<0||e<0)throw Error(n);return s.slice(b,e);}
function def(s,n){const b=s.indexOf("def "+n),e=s.indexOf("\n\n",b);if(b<0||e<0)throw Error(n);return s.slice(b,e).trimEnd();}
function args(h){let p=h.indexOf("\n"),r=[];while(p<h.length){while(/\s/.test(h[p]))p++;if(h[p]!=="(")break;let d=0,b=p;do{const c=h[p++];if(c==="(")d++;else if(c===")")d--;}while(d&&p<h.length);if(d)throw Error("binder");const z=h.slice(b+1,p-1);r.push(...z.slice(0,z.indexOf(":")).trim().split(/\s+/));}return r;}

ck("Exact two imports",eq((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),a.imports)&&a.imports.length===2);
ck("Only two public and one private theorem",(s.match(/^theorem /gm)||[]).length===2&&(s.match(/^private theorem /gm)||[]).length===1);
ck("No proof hole choice or new age transport",!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|canonical_exists|orbit_add)\b/.test(s));
ck("Options unchanged from parent",eq(s.match(/^set_option .+$/gm),p.match(/^set_option .+$/gm)));
for(let i=0;i<2;i++){const e=a.endpoints[i],h=header(s,e.short_name),old=pa.endpoints[i];
ck("Literal full10 source API type "+i,h===e.full_public_type&&t.types[e.name]===h&&eq(args(h),e.argument_order)&&args(h).length===10);
ck("All original caller inputs byte-exact "+i,h.replace("theorem "+e.short_name,"theorem "+old.short_name).replaceAll("CanonicalFourIncomingFifth","CanonicalFourIncoming")===header(p,old.short_name));
ck("Full imported example plus argument order "+i,audit.includes(h.replace("theorem "+e.short_name,"example")+" := by\n  exact "+e.short_name+" "+e.argument_order.join(" ")));
ck("Full imported and source axiom inventories "+i,audit.includes("#check @"+e.name)&&audit.includes("#print axioms "+e.name)&&s.includes("#print axioms "+e.short_name));}
ck("Exactly two imported examples",(audit.match(/^example$/gm)||[]).length===2);
const data=def(s,"FifthColumnData"),canonical=def(s,"CanonicalFourIncomingFifth"),oldCanonical=def(p,"CanonicalFourIncoming");
ck("Local definitions fully exposed in API/type packet",a.full_definitions.FifthColumnData===data&&a.full_definitions.CanonicalFourIncomingFifth===canonical&&t.full_definitions.FifthColumnData===data&&t.full_definitions.CanonicalFourIncomingFifth===canonical);
const rawName="four_incoming_ten_four_eighteen_nine_fifth_column_return",h=header(g,rawName),rawResult=h.slice(h.lastIndexOf(" :\n")+4);
ck("Definitionally exact full13 raw conclusion",norm(data.slice(data.indexOf(":=")+2))===norm(rawResult)&&rawResult.split("∧").length===13);
ck("Full raw23 type bound to source",h===gt.types[0]&&args(h).length===23);
ck("Prior return predicate retained first",norm(data.slice(data.indexOf(":=")+2)).startsWith("FourIncomingReturn v c b a V C B A ∧"));
ck("Exact oldest correlated split including free final cut",a.full_definitions.OldestFourteenFifth===def(g,"OldestFourteenFifth")&&t.full_definitions.OldestFourteenFifth===def(g,"OldestFourteenFifth"));

ck("Only canonical name and final predicate substituted",canonical.replace("def CanonicalFourIncomingFifth ","def CanonicalFourIncoming ").replace("\n    FifthColumnData ","\n    FourIncomingReturn ")===oldCanonical);
ck("Eight SAME witnesses and16 full facts retained",eq(a.witnesses,["a","A","b","B","c","C","v","V"])&&canonical.split("∧").length===17&&a.retained_fields.length===16);
const helper=s.slice(s.indexOf("private theorem canonical_fifth_of_return"),s.indexOf("\ntheorem four_reverse_add"));
const unpack=/obtain ⟨([\s\S]*?)⟩ := hret/.exec(helper)[1].split(",").map(x=>x.trim());
const packed=/  exact ⟨([\s\S]*?)⟩/.exec(helper)[1].split(",").map(x=>x.trim());
const first24=["a","A","b","B","c","C","v","V","ha","hb","hc","hv","haAdm","hbAdm","hcAdm","hvAdm","hAL","hda","hBA","hba","hCB","hcb","hVC","hvc"];
ck("Exact25 input bindings",eq(unpack,[...first24,"_hOld"]));
ck("Exact25 output bindings",eq(packed,[...first24,"hFifth"]));
ck("Full finite target join remains in result",canonical.includes("(∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i)")&&packed.includes("hda"));
const call="exact "+rawName+"\n      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)\n      V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba\n      (by rw [hAL]; exact hL)\n      ((hda 0 (by omega)).symm.trans h0)\n      ((hda 1 (by omega)).symm.trans h1)\n      ((hda 2 (by omega)).symm.trans h2)\n      ((hda 3 (by omega)).symm.trans h3)";
ck("Exactly one full23 raw call with original row order",helper.includes(call)&&helper.split("exact "+rawName).length-1===1);
for(let i=0;i<4;i++)ck("SAME target column transport "+i,helper.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")&&i<4,{bound:"4 <= L",direction:"nextColumns a A i = columnSum d L i"});
ck("Actual width equality supplies raw target width",helper.includes("(by rw [hAL]; exact hL)"));
ck("Numeric wrapper uses original public canonical provider",s.includes("(four_reverse_add_ten_four_eighteen_nine_return\n      n d L hn hd hL h0 h1 h2 h3)"));
ck("Actual wrapper preserves age4 and supplied d/L",s.includes("(actual196_ten_four_eighteen_nine_return\n      k d L hk hd hL h0 h1 h2 h3)")&&a.endpoints[1].full_public_type.includes("(hk : 4 ≤ k)")&&a.endpoints[1].full_public_type.endsWith("CanonicalFourIncomingFifth (orbit 196 (k-4)) d L"));

const files={"ZeroGapActualTenFourEighteenNineFifthColumnReturn.lean.txt":s,"API.json":I.files.api.body,"FullTypes.json":I.files.types.body,"ImportedAudit.lean.txt":audit};let n=0;
for(const f of v.files){let x=f.before;ck("Empty creation baseline "+f.path,x===""&&git(x)===f.before_git_blob);
for(const z of f.stages){if(x.slice(z.offset,z.offset+z.before.length)!==z.before)throw Error("creation preimage");x=x.slice(0,z.offset)+z.after+x.slice(z.offset+z.before.length);n++;}
ck("Complete creation source identity "+f.path,x===f.after&&x===files[f.path]&&git(x)===f.after_git_blob);
for(const z of [...f.stages].reverse()){if(x.slice(z.offset,z.offset+z.after.length)!==z.after)throw Error("creation inverse");x=x.slice(0,z.offset)+z.before+x.slice(z.offset+z.after.length);}
ck("Full creation inverse "+f.path,x===f.before);}
const d=v.definition_correspondence;let x=d.before;
ck("Definition correspondence linked to both exact sources",d.donor_source===I.files.parent.git_blob&&p.includes(d.before)&&s.includes(d.after));
for(const z of d.stages){if(x!==z.full_before||x.slice(z.offset,z.offset+z.before.length)!==z.before)throw Error("definition preimage");x=x.slice(0,z.offset)+z.after+x.slice(z.offset+z.before.length);if(x!==z.full_after)throw Error("definition postimage");}
ck("Two full definition correspondence stages",x===d.after&&d.stages.length===2);
for(const z of [...d.stages].reverse()){if(x.slice(z.offset,z.offset+z.after.length)!==z.after)throw Error("definition inverse");x=x.slice(0,z.offset)+z.before+x.slice(z.offset+z.after.length);}
ck("Exact original definition recovered",x===d.before);
const ai=JSON.parse(I.files.authorInput.body),author=new Function("input",I.files.authorVerifier.body)(ai);
ck("Author input matches source and exact parents",ai.source===s&&ai.old_numeric===p&&ai.raw_fifth===g);
ck("Exact author20 reproduction",eq(author,JSON.parse(I.files.authorChecks.body))&&author.check_count===20);
ck("Exact source-pending dependency boundaries",a.dependencies[0].source===git(p)&&a.dependencies[1].source===git(g)&&a.dependencies.every(x=>x.native==="PENDING")&&a.native_status==="PENDING"&&a.compiler_invocations===0&&a.new_census_queries===0);
return {schema:"p196-canonical104189-fifth-independent-mechanical-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,source:I.files.source.git_blob,
full_explicit_arguments:[10,10],same_witnesses:8,retained_original_fields:16,raw_result_fields:13,constructor_bindings:25,raw_call_arguments:23,creation_files:v.files.length,creation_stages:n,definition_correspondence_stages:d.stages.length,author20_reproduced:true,
execution:{lean:0,python:0,providers:0,archives:0,refs:0,census_queries:0},accepted_endpoint_delta:0};
}
