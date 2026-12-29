"use strict";
function reviewM201(input,H){
  const checks=[]; const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob};
  const s=input.source,a=input.audit,api=JSON.parse(input.api),inv=JSON.parse(input.inventory),dep=JSON.parse(input.dependencies),binding=JSON.parse(input.binding);
  const mod="P196.Actual196NongrowthAdjacency.ElevenThreeFiveCorrelatedAncestry";
  const pubs=[...s.matchAll(/^theorem\s+(\S+)/gm)].map(m=>mod+"."+m[1]);
  const raw={},expanded={},full={},args={},calls={},rawpins={},exppins={};
  function typ(src,name){const token="theorem "+name;const at=src.indexOf(token);if(at<0)throw Error("Missing theorem "+name);const start=at+token.length,end=src.indexOf(":= by",start);if(end<0)throw Error("Missing proof "+name);return src.slice(start,end)}
  function argumentsOf(t){const out=[];let i=0;while(true){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;const start=++i;let depth=1;while(depth&&i<t.length){if(t[i]==="(")depth++;if(t[i]===")")depth--;i++;}if(depth)throw Error("Unclosed binder");const v=t.slice(start,i-1),colon=v.indexOf(":");if(colon<0)throw Error("Untyped binder");out.push(...v.slice(0,colon).trim().split(/\s+/));}return out}
  const auditExamples=[...a.matchAll(/^example([\s\S]*?):= by\s*\n\s*exact ([^\n]+)\n/gm)];
  check("whole candidate source pin",pin(s,api.source));
  check("whole candidate audit pin",pin(a,api.audit));
  check("current source origin",api.source.commit===input.core&&api.source.path.endsWith("/sources/ElevenThreeFiveCorrelatedAncestry.lean.txt"));
  check("current audit origin",api.audit.commit===input.core&&api.audit.path.endsWith("/sources/ImportedAudit.lean.txt"));
  check("six public endpoints",pubs.length===6&&eq(pubs,api.endpoints)&&eq(pubs,inv.endpoints));
  check("six complete imported examples",auditExamples.length===6);
  check("single pending original import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),dep.direct_imports)&&eq(dep.direct_imports,["P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile"]));
  check("audit imports candidate",a.startsWith("import "+mod+"\n"));
  const plain=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no admitted or unauthorized proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(plain));
  check("source settings retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 400000"].every(x=>s.includes(x)));
  for(let i=0;i<pubs.length;i++){
    const e=pubs[i],short=e.slice(mod.length+1);raw[e]=typ(s,short);full[e]=raw[e].trim();args[e]=argumentsOf(raw[e]);rawpins[e]=H(raw[e]);
    expanded[e]=auditExamples[i]?.[1]||"";exppins[e]=H(expanded[e]);calls[e]=auditExamples[i]?.[2]||"";
    check("full public type "+short,raw[e]===api.raw_public_types[e]&&full[e]===api.full_public_types[e]);
    check("raw type pin "+short,eq(rawpins[e],api.raw_public_type_pins[e]));
    check("expanded imported type "+short,expanded[e]===raw[e]&&expanded[e]===api.raw_expanded_types[e]);
    check("explicit binder order "+short,eq(args[e],api.argument_order[e])&&args[e].length===api.explicit_argument_counts[e]);
    check("exact full imported call "+short,calls[e]===e+" "+args[e].join(" ")&&calls[e]===api.calls[e]);
    check("same actual196 caller "+short,raw[e].includes("(hcanon : Canonical (orbit 196 k) d W)")&&raw[e].includes("(hW : 5 ≤ W)"));
    check("source audit command "+short,(s.match(new RegExp("^#print axioms "+e.replace(/\./g,"\\.")+"$","gm"))||[]).length===1);
    check("import audit command "+short,(a.match(new RegExp("^#print axioms "+e.replace(/\./g,"\\.")+"$","gm"))||[]).length===1);
  }
  for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls","raw_public_type_pins","raw_expanded_type_pins"])check("API/inventory exact "+k,eq(api[k],inv[k]));
  check("actual source binding matches source",eq(binding.source,api.source));
  check("actual source binding matches audit",eq(binding.audit,api.audit));
  check("binding native pending",binding.native_acceptance===false);
  for(const id of ["M199","M198","OuterOne"]){
    const p=dep.providers[id],body=input.providers[id];
    check("whole supplier pin "+id,pin(body,p));
    for(const e of p.interfaces){
      const name=e.endpoint.split(".").at(-1),t=typ(body,name);
      check("whole consumed supplier interface "+name,t===e.raw_public_type);
      check("consumed supplier binder order "+name,eq(argumentsOf(t),e.argument_order));
    }
  }
  const cstart=s.indexOf("private def NgCell"),cend=s.indexOf("private theorem growing_outer_le_ten");
  const common=s.slice(cstart,cend);check("common helper exact literal pin",pin(common,dep.literal_helpers.common));
  check("common helper literal donor",input.providers.M199.includes(common.trimEnd()));
  const additionalStart=s.indexOf("private theorem growing_outer_le_ten"),additionalEnd=s.indexOf("private theorem ng_zero_one_output_le_nine");
  const additional=s.slice(additionalStart,additionalEnd);
  for(const n of dep.literal_helpers.additional.names){
    function body(text){const start=text.indexOf("private theorem "+n),next=text.indexOf("\nprivate theorem ",start+1);return text.slice(start,next<0?text.length:next).trimEnd()}
    check("additional helper literal body "+n,body(additional)===body(input.providers.M199));
  }
  check("additional helper exact content plus separator",pin(additional.slice(0,-1),dep.literal_helpers.additional));
  const last=raw[pubs[5]],parent=dep.providers.M198.interfaces.find(x=>x.endpoint.endsWith("actual196_two_five_seven_eight_high_third_selection")).raw_public_type;
  const parentConclusion=parent.slice(parent.indexOf("    k-1 < k")).trimEnd().replace(/\bt\b/g,"1");
  check("original M198 complete t=1 conclusion preserved",last.includes(parentConclusion+" ∧"));
  check("M199 original cut remains caller",args[pubs[5]].at(-1)==="hcut"&&last.includes("(hcut : carry (columnSum d W) (W-3) = 0)"));
  check("current fourth is conclusion only",!args[pubs[5]].some(x=>/h3|fourth/.test(x)));
  check("three SAME actual earlier rows retained",["Canonical (orbit 196 (k-1)) p L","Canonical (orbit 196 ((k-1)-1)) q L","Canonical (orbit 196 (((k-1)-1)-1)) r J"].every(x=>last.includes(x)));
  check("complete three column maps retained",(last.match(/∀ i : Nat, i </g)||[]).length===3);
  check("three physical carry witnesses retained",["a = carry (columnSum p L) (L-1)","v = carry (columnSum q L) (L-4)","f = carry (columnSum r J) (J-3)","g = carry (columnSum r J) (J-4)"].every(x=>last.includes(x)));
  check("pending dependencies not relabeled accepted",dep.native_acceptance===null&&dep.pending_transitive_chain.includes("M199")&&dep.pending_transitive_chain.includes("M198"));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-m201-independent-source-checks-v1",status:failed.length?"SOURCE_OBSERVER_FAIL":"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed,inventory:{module:mod,endpoints:pubs,raw_public_types:raw,raw_expanded_types:expanded,full_public_types:full,full_expanded_types:Object.fromEntries(pubs.map(e=>[e,expanded[e].trim()])),argument_order:args,explicit_argument_counts:Object.fromEntries(pubs.map(e=>[e,args[e].length])),calls,raw_public_type_pins:rawpins,raw_expanded_type_pins:exppins}};
}
if(typeof module!=="undefined")module.exports={reviewM201};
