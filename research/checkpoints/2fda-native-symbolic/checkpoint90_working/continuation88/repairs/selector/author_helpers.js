{
  "schema": "p196.fourteen-backward-selector.compatibility-helpers.v1",
  "execution": "Pure source/data checks only; no Lean/native/AST invocation.",
  "check_function": "function(x,P,E){const checks=[],ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name)},same=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;for(const[k,r]of Object.entries(x.records))ck(\"hash:\"+k,same(P(r.raw),r.pin),r.pin);const old=x.records.old.raw,now=x.records.current.raw,d=JSON.parse(x.records.delta.raw),master=JSON.parse(x.records.master.raw),log=x.records.log.raw;let forward=old;for(const o of d.operations){ck(\"unique_before:\"+o.label,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}let reverse=now;for(const o of [...d.operations].reverse()){ck(\"unique_after:\"+o.label,reverse.split(o.after).length===2);reverse=reverse.replace(o.after,o.before);}ck(\"full_forward\",forward===now);ck(\"full_reverse\",reverse===old);ck(\"three_edit_groups\",d.operations.length===3);ck(\"byte_delta\",x.records.current.pin.bytes-x.records.old.pin.bytes===107);const names=[...old.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]);ck(\"declaration_count\",names.length===21);let untouched=0;for(const n of names){const a=E(old,n).text,b=E(now,n).text,ia=a.indexOf(\" :=\"),ib=b.indexOf(\" :=\");ck(\"header_delimiter:\"+n,ia>=0&&ib>=0);ck(\"header_exact:\"+n,a.slice(0,ia)===b.slice(0,ib));if(a===b)untouched++;else ck(\"only_changed_decl:\"+n,[\"outer_seven_zero\",\"actual_fourteen_two_before\"].includes(n));}ck(\"nineteen_whole_spans\",untouched===19);for(const pat of [\"^import .+$\",\"^set_option .+$\",\"^#print axioms .+$\"]){ck(\"line_preservation:\"+pat,JSON.stringify(old.match(new RegExp(pat,\"gm\"))||[])===JSON.stringify(now.match(new RegExp(pat,\"gm\"))||[]));}ck(\"three_prints\",(now.match(/^#print axioms /gm)||[]).length===3);ck(\"target_regex_clear\",!/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m.test(now));const tr=master.targets[\"P196.Actual196FourteenBackwardSelector\"];ck(\"original_failed\",master.status===\"failed\"&&tr.status===\"failed\"&&tr.stage===\"strict_compile\");ck(\"original_source\",tr.source_sha256===x.records.old.pin.sha256);ck(\"original_log\",tr.build.log_sha256===x.records.log.pin.sha256);ck(\"original_exit\",tr.build.exit_code===1&&!tr.build.wall_timeout);ck(\"zero_complete\",master.completed_targets.length===0);ck(\"preserve_blocked\",JSON.stringify(master.blocked_targets)==='[\"P196.Actual196ThreeElevenPredecessor\"]');ck(\"three_original_errors\",(log.match(/error:/g)||[]).length===3);for(const at of [\"176:36\",\"387:8\",\"390:8\"])ck(\"original_diagnostic:\"+at,log.includes(\".lean:\"+at+\": error:\"));ck(\"original_sorryAx_rejected\",log.includes(\"sorryAx\"));ck(\"private_hg_preserved\",E(old,\"outer_seven_zero\").text.split(\" := by\")[0]===E(now,\"outer_seven_zero\").text.split(\" := by\")[0]);ck(\"hg_used_without_extra_hypotheses\",E(now,\"outer_seven_zero\").text.includes(\"have ha : a < 10 := by\\n    clear hr hc he\\n    omega\"));ck(\"three_alias_normalized\",now.includes(\"change columnSum e L 1 = 3 at he3\"));ck(\"eight_alias_normalized\",now.includes(\"change columnSum e L 1 = 8 at he8\"));ck(\"actual_q_retained\",now.includes(\"let q := columnSum e J\")&&now.includes(\"subst J\"));for(const a of x.api.defining_apis){ck(\"API_span:\"+a.name,same(P(a.body),a.span_pin));ck(\"API_exact:\"+a.name,x.api_raw_sources[a.key].includes(a.body));}const survivors=[];for(let a=0;a<10;a++)for(let r=0;r<2;r++){const c=0;if(c===Math.floor(a/10)&&Math.floor((a+r)/10)===0&&7+10*c===2*a+r)survivors.push([a,c,r]);}ck(\"private_scalar_complete\",JSON.stringify(survivors)===\"[[3,0,1]]\");const oldAccepted=x.original_closure.records.filter(r=>r.status.startsWith('ACCEPTED')),newAccepted=x.current_closure.records.filter(r=>r.status.startsWith('ACCEPTED'));ck('accepted_metadata_exact',JSON.stringify(oldAccepted)===JSON.stringify(newAccepted));ck('project_edges_exact',JSON.stringify(x.original_closure.project_edges)===JSON.stringify(x.current_closure.project_edges));ck('Std_edges_exact',JSON.stringify(x.original_closure.std_edges)===JSON.stringify(x.current_closure.std_edges));ck('closure_count',x.current_closure.counts.modules===84&&x.current_closure.counts.accepted===83&&x.current_closure.counts.pending===1);ck('current_closure_pin',same(x.current_closure.records.at(-1).source,x.records.current.pin));return{checks,counts:{data:checks.length,passed:checks.length,failed:0}};}",
  "declaration_extractor": "function(raw,name,index=0){const hits=[...raw.matchAll(new RegExp(\"^(?:private )?(?:def|theorem|structure|abbrev) \"+name+\"(?=[\\\\s(:])\",\"gm\"))];if(!hits[index])throw Error(name);const start=hits[index].index,tail=raw.slice(start+1),endHit=/\\n(?:private )?(?:def|theorem|structure|abbrev|instance|end|namespace|#print)\\b/.exec(tail),end=endHit?start+1+endHit.index+1:raw.length;return{start,end,text:raw.slice(start,end)};}",
  "pin_function": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
  "codec_bundle": {
    "blob": "c730c21af7cff9de7ddbd667d6105909d6e1e3d0",
    "sha256": "61f7d7ab76d8f29177d16451b1520c34011e98013debde6fbe7c5d70a397cec3",
    "bytes": 11407
  },
  "record_inputs": {
    "old": {
      "blob": "71c6e999e146ea7cd778e33a8cfa60a9e27a065f",
      "sha256": "da1aa60443740381ea5b78a3a6e10419c7681b917c394a537b6e1da26fdd9f82",
      "bytes": 17075,
      "mode": 292
    },
    "current": {
      "blob": "e5a082680ecdbe473d8836f165b96391c1b8d72d",
      "sha256": "68d17f504d7f04761b39d033cd6cfd47e2e996b084f08f0cda02708a28727658",
      "bytes": 17182,
      "mode": 292
    },
    "delta": {
      "blob": "aae2ddb737c6122d2b82476ab1d4143b350df47a",
      "sha256": "6461a4fd52fef8e1b46a3fdaea1e8873998872f148ce4d85a33665d9df97e842",
      "bytes": 19224,
      "mode": 292
    },
    "log": {
      "blob": "4701cc1bfca08e244a64c92ea9883f11b1c32618",
      "sha256": "ce72384156435c893bf04653cd3892e3450a71217c1990fbae2e0561bdde79b1",
      "bytes": 1326,
      "mode": 292
    },
    "master": {
      "blob": "f3ccdff8c1ce014f6c5642ee8092177e8066a944",
      "sha256": "07877dffacf0f8a33e067c38ccbc6ff4b7f7661f30fa870b71ab6faff85bad13",
      "bytes": 7005,
      "mode": 292
    },
    "prior": {
      "blob": "0d634912487c48fb0dc273be1aa52a1fa8f61bea",
      "sha256": "20d9c004530fc7752314ac8798cd0ab7cc79a73268462848a88d809adb092f11",
      "bytes": 7246,
      "mode": 292
    }
  },
  "API_input": {
    "blob": "9ada834b945b225db3800b32a34f00e38fc82809",
    "sha256": "dd244592d11a22fd7eec91d12d78c4ff47ae850988de7812f89ffb57d22c0828",
    "bytes": 55875,
    "mode": 292
  },
  "API_source_inputs": {
    "FourteenRepair:Current": {
      "blob": "e5a082680ecdbe473d8836f165b96391c1b8d72d",
      "sha256": "68d17f504d7f04761b39d033cd6cfd47e2e996b084f08f0cda02708a28727658",
      "bytes": 17182,
      "mode": 292
    },
    "SixteenTen:AcceptedPrevious": {
      "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
      "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
      "bytes": 6941,
      "mode": 292
    },
    "Onset14:FoundationSource": {
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "bytes": 218799,
      "mode": 292
    }
  },
  "current_closure": {
    "blob": "c70d6cbaaf0ff843187317dd05545c4a01d4cfd0",
    "sha256": "50c7a8d68bc6c19d83a8a8e00cc15f6d2cadfee40eed71a33e2483e0d2f77d81",
    "bytes": 59772,
    "mode": 292
  },
  "original_closure_recipe": "Use current closure and replace only P196.Actual196FourteenBackwardSelector.source with original source pin; imports/order/accepted records are identical.",
  "expected": {
    "data": 109,
    "manual": 6,
    "total": 115
  },
  "qualification": "The six manual scope dispositions are recorded in the audit; they are not counted as executable data assertions."
}
