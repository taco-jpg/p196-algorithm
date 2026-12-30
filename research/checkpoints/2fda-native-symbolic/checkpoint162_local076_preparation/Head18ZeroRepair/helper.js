{
  "schema": "p196.head18-zero-certificate.native075-repair01.metadata-helper.v1",
  "status": "METADATA_ONLY_NO_NATIVE",
  "functions": {
    "identity": "function identity(raw) {\n  const bytes = s => {const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;};\n  const hex=x=>(x>>>0).toString(16).padStart(8,\"0\");\n  const pad=a=>{const b=a.slice(),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;};\n  const rol=(a,n)=>(a<<n)|(a>>>(32-n)),ror=(a,n)=>(a>>>n)|(a<<(32-n));\n  function sha1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}const v=[A,B,C,D,E];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])|0;}return h.map(hex).join(\"\");}\n  function sha256(a){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64);for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const s1=ror(E,6)^ror(E,11)^ror(E,25),ch=(E&F)^(~E&G),t1=(H+s1+ch+k[i]+w[i])|0,s0=ror(A,2)^ror(A,13)^ror(A,22),maj=(A&B)^(A&C)^(B&C),t2=(s0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return h.map(hex).join(\"\");}\n  const b=bytes(raw);return{blob:sha1(bytes(\"blob \"+b.length+\"\\0\").concat(b)),sha256:sha256(b),bytes:b.length};\n}",
    "declarations": "function declarations(raw,H){\n const re=/^(private )?(theorem|lemma|def|structure|abbrev|inductive)\\s+([A-Za-z0-9_'.]+)/gm,all=[...raw.matchAll(re)];\n return all.map((m,i)=>{let end=i+1<all.length?all[i+1].index:raw.length;const cut=raw.slice(m.index,end).search(/^#print axioms |^end(?:\\s|$)/m);if(cut>=0)end=m.index+cut;const text=raw.slice(m.index,end).trimEnd();let h=text;const b=text.indexOf(\":=\"),w=text.search(/\\bwhere\\b/);if([\"structure\",\"inductive\"].includes(m[2])&&w>=0)h=text.slice(0,w+5);else if(b>=0)h=text.slice(0,b).trimEnd();return{name:m[3],kind:m[2],visibility:m[1]?\"private\":\"public\",start:m.index,end:m.index+text.length,line:raw.slice(0,m.index).split(\"\\n\").length,header:h,header_pin:H(h),complete_text:text,complete_pin:H(text)};});\n}",
    "build": "function buildHead18Zero075Repair(input,H,E) {\n const {old,current,log,provider,provider_doc,edits}=input;\n const checks=[],check=(id,ok,evidence)=>checks.push({id,status:ok?\"PASS\":\"FAIL\",evidence});\n const samePin=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;\n const od=E(old.raw,H), nd=E(current.raw,H), changed=new Set(edits.map(e=>e.declaration));\n check(\"old-source.identity\",samePin(H(old.raw),old.pin),old.pin);\n check(\"current-source.identity\",samePin(H(current.raw),current.pin),current.pin);\n check(\"original-strict-log.identity\",samePin(H(log.raw),log.pin),log.pin);\n check(\"current-source.publication\",current.publication.created&&current.publication.full_readback,current.publication);\n check(\"declaration-order\",JSON.stringify(od.map(d=>d.name))===JSON.stringify(nd.map(d=>d.name)),{count:od.length});\n for(let i=0;i<od.length;i++){\n   check(\"unchanged-header.\"+od[i].name,od[i].header===nd[i].header,{old:od[i].header_pin,current:nd[i].header_pin});\n   if(!changed.has(od[i].name))check(\"unchanged-declaration.\"+od[i].name,od[i].complete_text===nd[i].complete_text,{old:od[i].complete_pin,current:nd[i].complete_pin});\n }\n for(const e of edits){\n   const o=od.find(d=>d.name===e.declaration),n=nd.find(d=>d.name===e.declaration);\n   check(\"minimal-forward.\"+e.declaration,o.complete_text.replace(\" <;> decide\",\" <;> unfold BreaksSixReflection <;> decide\")===n.complete_text,{old:o.complete_pin,current:n.complete_pin});\n   check(\"minimal-reverse.\"+e.declaration,n.complete_text.replace(\" <;> unfold BreaksSixReflection <;> decide\",\" <;> decide\")===o.complete_text,{restored:o.complete_pin});\n }\n check(\"whole-source-forward\",old.raw.replaceAll(\" <;> decide\",\" <;> unfold BreaksSixReflection <;> decide\")===current.raw,{insertions:5});\n check(\"whole-source-reverse\",current.raw.replaceAll(\" <;> unfold BreaksSixReflection <;> decide\",\" <;> decide\")===old.raw,{old:old.pin});\n const imports=r=>[...r.matchAll(/^import\\s+(\\S+)$/gm)].map(m=>m[1]);\n const options=r=>[...r.matchAll(/^set_option\\s+.+$/gm)].map(m=>m[0]);\n const prints=r=>[...r.matchAll(/^#print axioms\\s+(\\S+)$/gm)].map(m=>m[1]);\n check(\"imports.unchanged\",JSON.stringify(imports(old.raw))===JSON.stringify(imports(current.raw)),imports(current.raw));\n check(\"options.unchanged\",JSON.stringify(options(old.raw))===JSON.stringify(options(current.raw)),options(current.raw));\n check(\"audit-order.unchanged\",JSON.stringify(prints(old.raw))===JSON.stringify(prints(current.raw)),prints(current.raw));\n const errors=[...log.raw.matchAll(/\\.lean:(\\d+):\\d+: error: failed to synthesize\\n  Decidable \\(BreaksSixReflection/g)];\n check(\"failure-kind-complete\",errors.length===43&&(log.raw.match(/: error:/g)||[]).length===43,{diagnostics:errors.length,lines:[...new Set(errors.map(x=>Number(x[1])))]});\n check(\"repair-sites-exact\",edits.length===5&&edits.every(e=>/^level[0-4]_nonreflection$/.test(e.declaration)),[...changed]);\n check(\"no-new-proof-token\",!/\\b(?:sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/gm.test(current.raw),{comments_and_code_checked:true});\n check(\"direct-provider-source\",samePin(provider.source,provider_doc.pin)&&samePin(H(provider_doc.raw),provider_doc.pin),{module:provider.module,source:provider.source,object:provider.object});\n const scope=[\n  \"All43 original diagnostics are failure to synthesize Decidable for the named BreaksSixReflection proposition at five literal case-split proof sites.\",\n  \"The correction unfolds that existing proposition at each case before the unchanged ordinary decide tactic. It exposes only disjunctions of inequality between Nat list entries; no classical instance or axiom is added.\",\n  \"Every one of the60 declaration headers is exact. The other55 whole declarations are byte-identical, including BreaksSixReflection, level0 through level4, all43 prefixPredecessors row equalities, all five closure lemmas and the public certificate.\",\n  \"No predecessor enumeration, source-data regeneration, kernel decision, Lean compile, replay, imported audit, provider operation or object codec is executed in this repair preparation.\",\n  \"The original075 source and full original strict log are retained. The rejected log's recovery-generated sorryAx is not acceptance evidence. The corrected source remains native pending.\",\n  \"The actual763235 consumer was blocked according to Root's original075 result, with no compilation. Its source and every other075 target are unchanged.\",\n  \"The exact current accepted PrefixInverse source/object pair is reused from the existing427 snapshot. This packet does not claim a newly checked428 closure or a new accepted object.\"\n ];\n const changes=edits.map(e=>({name:e.declaration,old_line:od.find(d=>d.name===e.declaration).line,old_header:od.find(d=>d.name===e.declaration).header,current_header:nd.find(d=>d.name===e.declaration).header,old_complete:e.old,current_complete:e.current,old_pin:H(e.old),current_pin:H(e.current)}));\n const delta={schema:\"p196.head18-zero-certificate.native075-repair01.delta.v1\",status:\"SOURCE_ONLY_UNEXECUTED\",module:current.module,old_source:old.pin,current_source:current.pin,original_strict_log:log.pin,rule:{old:\" <;> decide\",current:\" <;> unfold BreaksSixReflection <;> decide\",exact_occurrences:5},changes,unchanged:{headers:60,whole_declarations:55,imports:true,options:true,public_export_order:true,data_table_definitions:true,prefix_predecessor_equalities:43,actual_consumers:true},mathematical_credit:0};\n const ns=\"Actual196SourceNineHeadEighteenZeroCertificate\",endpoint=ns+\".head_eighteen_czero_sixth_certificate\";\n const target={key:\"head18-zero-certificate\",module:current.module,namespace:ns,source:current.pin,imports:imports(current.raw),endpoints:[endpoint],ordered_public_endpoints:[endpoint],ordered_audit_endpoints:[endpoint],native_status:\"NEVER_STARTED\",current_source_invocations:0,prior_source_invocation_count:0,prior_native_calls:{strict_build:0,official_replay:0,imported_audit:0},expected_object:null,source_peer_status:\"PENDING_INDEPENDENT_DELTA_REVIEW\",repair_mathematical_credit:0,original_target_fields_not_present_here:\"Preserve Root's original075 target flags and policy; this record changes only source identity and current-source invocation qualification.\",observed_previous_source:{source:old.pin,run_id:52689756012,job_id:163063453988,commit:\"6077af181c04dceae3b780ed868688f39af6b191\",strict_status:\"FAILED_STRICT\",original_strict_log:log.pin,known_native075_calls:{strict_build:1,official_replay:0,imported_audit:0},qualification:\"Counts apply to the observed075 invocation only; no earlier unknown invocation is reconstructed.\"}};\n const contract={schema:\"p196.head18-zero-certificate.native075-repair01.complete-contract.v1\",status:\"SOURCE_ONLY_NATIVE_PENDING\",module:current.module,original_source:old,corrected_source:current,original_failure:{strict_log:log,observed_run:target.observed_previous_source,unavailable_result_pin:\"Root owns full original result; not invented in this repair packet.\"},complete_defining_documents:[{...provider_doc,selected:E(provider_doc.raw,H).filter(d=>d.name===\"prefixPredecessors\")},{module:current.module,pin:current.pin,raw:current.raw,selected:nd.filter(d=>d.name===\"BreaksSixReflection\"||changed.has(d.name)||d.name===\"head_eighteen_czero_sixth_certificate\")}],direct_provider:provider,delta,scope,declarations:nd.map((d,i)=>({name:d.name,kind:d.kind,visibility:d.visibility,header:d.header,header_pin:d.header_pin,current_complete_pin:d.complete_pin,old_complete_pin:od[i].complete_pin,disposition:changed.has(d.name)?\"ONLY_UNFOLD_INSERTED_BEFORE_DECIDE\":\"BYTE_IDENTICAL\"})),target,operations:{native:0,proof_replay:0,kernel_decisions:0,inverse_enumeration:0,object_codecs:0,provider_restoration:0,old_author_data_reproduction:0,old_peer_reproduction:0,current_delta_metadata_validation:1}};\n const audit={schema:\"p196.head18-zero-certificate.native075-repair01.audit.v1\",status:checks.some(c=>c.status===\"FAIL\")?\"FAILED_METADATA\":\"PASS_METADATA_ONLY\",checks,counts:{checks:checks.length,pass:checks.filter(c=>c.status===\"PASS\").length,fail:checks.filter(c=>c.status===\"FAIL\").length,headers:60,whole_declarations_unchanged:55,private_bodies_changed:5,data_rows_unchanged:43,public_exports:1},operations:contract.operations};\n return {delta,contract,audit,target};\n}"
  },
  "inputs": {
    "old_source": {
      "blob": "4c5955b8bcb3506c9da04a0676b35df0ac1fe2c3",
      "sha256": "09908f4b4e84f7416649f0538c624ab60e61095bef76b38718cff316883ca91d",
      "bytes": 21066
    },
    "current_source": {
      "blob": "8fdea3bd9500c327da60665e012cac4b1d195dcc",
      "sha256": "50ff8165f91e781c5eb1cde2bb79e3bd6d44ad3b341224f749d8ff803fbf5bbf",
      "bytes": 21221
    },
    "original_strict_log": {
      "blob": "a7d1a98baa92e0c85b79e8a1e4e08536ac9d2e19",
      "sha256": "1f50d6f7025f06169f3da5e8485f0063b065dc76257bf46204bb99f233bfddca",
      "bytes": 14660
    },
    "direct_provider": {
      "module": "P196.Agent104P620Witness.PrefixInverse",
      "source": {
        "blob": "c9ba79545ec486297946c418014190f1e6f3a1f0",
        "sha256": "0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e",
        "bytes": 10333
      },
      "object": {
        "blob": "041e8cd73f6159c35361b55dcd1cb7591a36702f",
        "sha256": "d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc",
        "bytes": 621872
      },
      "imports": [
        "Std"
      ],
      "locators": {
        "source": {
          "kind": "public_git_utf8_source_blob",
          "repository": "taco-jpg/p196-algorithm",
          "pin": {
            "blob": "c9ba79545ec486297946c418014190f1e6f3a1f0",
            "sha256": "0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e",
            "bytes": 10333
          },
          "publication_status": "PUBLIC_GIT_BLOB_FETCHED_EXACT",
          "qualification": "Original literal source text was fetched and all three full identities matched; no source regeneration."
        },
        "object": {
          "kind": "existing_exporter04_record_segments",
          "complete_record_locator": {
            "path": "objects/P196/Agent104P620Witness/PrefixInverse.olean",
            "module": "P196.Agent104P620Witness.PrefixInverse",
            "kind": "object",
            "encoding": "zlib+base64",
            "raw": {
              "bytes": 621872,
              "sha256": "d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc",
              "git_blob_sha1_computed": "041e8cd73f6159c35361b55dcd1cb7591a36702f"
            },
            "record_text": {
              "blob": "2e6570dafa209b39ea99afc6109feaf9552a231e",
              "sha256": "258845995dbc71f98efff1b4a353af3e321b4b467e72fbf0e120cbd38e82ddcf",
              "bytes": 271096
            },
            "segments": [
              {
                "part_index": 1,
                "part": {
                  "blob": "ed4812867d99f731b33600964f04e5d6b1627e29",
                  "sha256": "435cdffaa8362e267fc1a9f487a73525e8fc42bfc8683b29dfff582b88263d43",
                  "bytes": 1572864,
                  "path": "packet.part-0001.jsonpart"
                },
                "part_start": 283227,
                "part_end_exclusive": 554323,
                "packet_start": 1856091,
                "packet_end_exclusive": 2127187
              }
            ],
            "compressed_base64_characters": 270856,
            "preparation_authority": "Fresh exact original encoded JSON slice identity; raw payload not decoded"
          },
          "codec": "zlib+base64",
          "original_authority": {
            "restoration_map": {
              "blob": "3f671347b8b2fde9331c7333023ef2cafe5314ee",
              "sha256": "ee08f95ef4d955b9f45206be64269b673ca9b991f6d0376fdd6d3721c35f0ce7",
              "bytes": 50008,
              "mode": 292
            },
            "root_terminal_binding": {
              "blob": "83dcbeac1bd534d42d849d3fa71d9c907b94a814",
              "sha256": "9428c3de3fd25e8cde1433d591020013bd565317ee1508e6fb2dadd1c761d402",
              "bytes": 2698,
              "mode": 292
            },
            "export_inventory": {
              "blob": "d4e9ee17805de0064bb7b2656546d426ebf0428b",
              "sha256": "e290d5d0adf9d397438d528adbd0a50107bbf997c73f7b917efce6c51beba4a7",
              "bytes": 47591,
              "mode": 292
            },
            "packet": {
              "bytes": 14777717,
              "git_blob_sha1_computed": "b63f392e04a7419dfd87ce884269b226cf462f1e",
              "sha256": "dbc485a47497b399ee738b4a86866d418663af127a8907efe80160f2828ec2f4"
            },
            "source_commit": "3708353fb915afa97247672fd8e01ac13683fc58",
            "report_commit": "0ae1458300540181c81ae9e1480d432d7b95102d"
          }
        }
      }
    },
    "complete_contract": {
      "blob": "ca5ada522b0190d541d259edb9e1ec3c5e1c3a29",
      "sha256": "52fccdd90f5ab3771ee6ee4aa4a00f1e64173f43a596bb6e65289ab1c579b0c3",
      "bytes": 171018
    }
  },
  "outputs": {
    "delta": {
      "blob": "080f365d9a29c34b024033d66d30621063bc2b33",
      "sha256": "6aca0c07543677f2bf08f89fb92df0519074dcff97b190ea9573c87f7396f6c6",
      "bytes": 7859
    },
    "contract": {
      "blob": "ca5ada522b0190d541d259edb9e1ec3c5e1c3a29",
      "sha256": "52fccdd90f5ab3771ee6ee4aa4a00f1e64173f43a596bb6e65289ab1c579b0c3",
      "bytes": 171018
    },
    "audit": {
      "blob": "97791a147df4807d217934d14aa07b75d753f94d",
      "sha256": "49ec7a8adc193cb6212152352e8d160a69075e07b74a57613fbaa6771b09c305",
      "bytes": 67033
    },
    "target": {
      "blob": "55ba55632a19a65079fc9296d96a60f4c489ce91",
      "sha256": "7832023eb5cfa311f29872b39ccf82ffd1bef8da90dff105f8d8b198506d759f",
      "bytes": 2112
    }
  },
  "observed_counts": {
    "checks": 139,
    "pass": 139,
    "fail": 0,
    "headers": 60,
    "whole_declarations_unchanged": 55,
    "private_bodies_changed": 5,
    "data_rows_unchanged": 43,
    "public_exports": 1
  },
  "recipe": "Recover old/current/log/direct_provider from the complete contract; provider_doc is its first complete_defining_documents item; edits are delta.changes mapped to {declaration:name,old:old_complete,current:current_complete}. Call build once only if independent metadata reproduction is required. No Lean, table enumeration or codec is part of this helper.",
  "operations": {
    "native": 0,
    "proof_replay": 0,
    "kernel_decisions": 0,
    "inverse_enumeration": 0,
    "object_codecs": 0,
    "provider_restoration": 0,
    "old_author_data_reproduction": 0,
    "old_peer_reproduction": 0,
    "current_delta_metadata_validation": 1
  }
}
