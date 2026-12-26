{
  "schema": "actual196-history04-interface-repair-author-checker-v1",
  "scope": "DATA_ONLY pure V8 source, identity, exact delta, original diagnostics and API checks; no Lean parser, compiler, evaluator, native process or accepted binary invoked",
  "audit_function": "function(ctx){\n const checks=[];const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});};\n const id=x=>({blob:pinOf(x).blob,sha256:pinOf(x).sha256,bytes:pinOf(x).bytes});\n const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const old=ctx.old.raw,cur=ctx.current.raw,s=ctx.staged;\n for(const [label,x] of [[\"old\",ctx.old],[\"current\",ctx.current],[\"original_log\",ctx.log],[\"original_build\",ctx.build],[\"original_target\",ctx.target],...ctx.consumers.map((v,i)=>[\"consumer_\"+i,v])]){\n  const p=id(x.raw);for(const f of [\"blob\",\"sha256\",\"bytes\"])check(label+\" exact \"+f,p[f]===x.pin[f],{expected:x.pin[f],actual:p[f]});\n }\n const occurrences=(raw,x)=>raw.split(x).length-1;\n check(\"one old declaration site\",occurrences(old,s.needle)===1);\n check(\"one new escaped declaration site\",occurrences(cur,s.replacement)===1);\n check(\"original character offset\",old.indexOf(s.needle)===s.offset,s.offset);\n check(\"current character offset\",cur.indexOf(s.replacement)===s.offset,s.offset);\n check(\"full forward reconstruction\",old.slice(0,s.offset)+s.replacement+old.slice(s.offset+s.needle.length)===cur);\n check(\"full reverse reconstruction\",cur.slice(0,s.offset)+s.needle+cur.slice(s.offset+s.replacement.length)===old);\n check(\"UTF8 increase is exactly four\",id(cur).bytes-id(old).bytes===4);\n check(\"same terminated line count\",old.split(\"\\n\").length===cur.split(\"\\n\").length);\n const lines=(raw,prefix)=>raw.split(\"\\n\").filter(x=>x.startsWith(prefix));\n for(const prefix of [\"import \",\"namespace \",\"end \",\"set_option \",\"#print axioms \"])check(\"unchanged \"+prefix.trim(),equal(lines(old,prefix),lines(cur,prefix)),lines(cur,prefix));\n check(\"two exact public prints\",lines(cur,\"#print axioms \").length===2);\n const re=/^(?:(?:private|protected|noncomputable)\\s+)?(structure|def|theorem|instance)\\b[^\\n]*/gm;\n const spans=raw=>{const m=Array.from(raw.matchAll(re));return m.map((v,i)=>({kind:v[1],start:v.index,text:raw.slice(v.index,i+1<m.length?m[i+1].index:raw.indexOf(\"#print axioms \",v.index)),first_line:v[0]}));};\n const a=spans(old),b=spans(cur);\n check(\"twelve declarations preserved\",a.length===12&&b.length===12,a.map(x=>x.first_line));\n for(let i=0;i<a.length;i++){\n  check(\"declaration \"+i+\" first line unchanged\",a[i].first_line===b[i].first_line,a[i].first_line);\n  check(\"declaration \"+i+\" exact span disposition\",a[i].first_line===\"structure Spec where\"?a[i].text.replace(s.needle,s.replacement)===b[i].text:a[i].text===b[i].text,{kind:a[i].kind,only_quoted_field:a[i].first_line===\"structure Spec where\"});\n }\n check(\"exact projection spelling retained\",cur.includes(\"match r.prefix[i]? with\")&&old.includes(\"match r.prefix[i]? with\"));\n check(\"no weakened linter or proof option\",lines(cur,\"set_option \").every((v,i)=>v===lines(old,\"set_option \")[i]));\n const log=ctx.log.raw,build=JSON.parse(ctx.build.raw),target=JSON.parse(ctx.target.raw),master=JSON.parse(ctx.master.raw);\n check(\"original parser failure line25 preserved\",log.includes(\":25:10: error: unexpected identifier; expected prec\"));\n check(\"original absent field cascade preserved\",log.includes(\"environment does not contain 'Actual196AZeroTagTwoFourteenClock.Spec.prefix'\"));\n check(\"original strict failure\",build.exit_code===1&&build.status===\"failed\"&&!build.wall_timeout);\n check(\"original strict flags\",build.command.includes(\"-DwarningAsError=true\")&&build.command.includes(\"-j1\"));\n check(\"original log digest bound\",build.log_sha256===ctx.log.pin.sha256);\n check(\"target bound to old source\",target.source_sha256===ctx.old.pin.sha256&&target.module===ctx.module);\n check(\"target failed first compile\",target.status===\"failed\"&&target.stage===\"strict_compile\"&&target.completed_predecessors.length===0);\n check(\"target build equals separate build\",equal(target.build,build));\n check(\"original master failed\",master.status===\"failed\"&&master.completed_targets.length===0);\n check(\"original two consumers blocked\",equal(master.blocked_targets,ctx.consumer_modules));\n for(const x of ctx.consumers){\n  const imports=lines(x.raw,\"import \").map(s=>s.slice(7));\n  check(x.module+\" imports same Interface\",imports.includes(ctx.module),imports);\n  check(x.module+\" no field spelling replacement needed\",!/\\bprefix\\b/.test(x.raw));\n  check(x.module+\" no consumer source delta\",x.pin.blob===ctx.cut.targets[x.module].source.blob);\n }\n check(\"escape begin exact Lean4.19 declaration\",ctx.meta.raw.includes(\"def idBeginEscape := '«'\"));\n check(\"escape end exact Lean4.19 declaration\",ctx.meta.raw.includes(\"def idEndEscape   := '»'\"));\n check(\"escape predicates exact\",ctx.meta.raw.includes(\"def isIdBeginEscape (c : Char) : Bool := c = idBeginEscape\")&&ctx.meta.raw.includes(\"def isIdEndEscape (c : Char) : Bool := c = idEndEscape\"));\n check(\"identifier parser consumes delimiters\",ctx.basic.raw.includes(\"let startPart := input.next' i h\")&&ctx.basic.raw.includes(\"let s         := takeUntilFn isIdEndEscape c (s.setPos startPart)\")&&ctx.basic.raw.includes(\"let r := .str r (input.extract startPart stopPart)\"));\n check(\"identifier Name excludes escape delimiters\",s.replacement.trim().split(\" : \")[0].slice(1,-1)===\"prefix\");\n check(\"original expected field identity retained\",ctx.module===\"P196.Actual196AZeroTagTwoFourteenInterface\"&&cur.includes(\"structure Spec where\\n  grow : Nat\\n  «prefix» : List Nat\"));\n check(\"unchanged group topology\",ctx.cut.groups.finite_rows.closure.project_edges.length===3&&ctx.cut.groups.finite_rows.closure.accepted_count===1&&ctx.cut.groups.finite_rows.closure.target_count===3);\n const banned=/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m;\n check(\"raw source guard remains clear\",!banned.test(cur));\n check(\"exact frozen runtime guard retained\",ctx.controller.raw.includes(\"assert not re.search(r'\\\\b(sorry|admit|native_decide|unsafe)\\\\b|^\\\\s*axiom\\\\s',data.decode(),re.M)\"));\n return{checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),declarations:b.map(x=>({kind:x.kind,first_line:x.first_line,span_pin:id(x.text)})),current_source:id(cur),old_source:id(old)};\n}",
  "pin_function": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
  "dependencies": [
    "DataUtf8Function",
    "DataSha1BytesFunction",
    "DataSha256BytesFastFunction"
  ],
  "context_pins": {
    "old": {
      "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
      "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
      "bytes": 2962
    },
    "current": {
      "blob": "352390dcf70aadcb686fa1546eae1715f8be395e",
      "sha256": "fa74ef9e9f80bbb28351c0d5df69c304407aee337de47022e040e2cc7c1c12d8",
      "bytes": 2966
    },
    "log": {
      "blob": "2e01860e10804fc8cf5ae7c56bfe2251a64d96e1",
      "sha256": "0b3329572d179bfe5514b25b190ad688752e8b864c3111f7c3a4acc4b71b2d5e",
      "bytes": 1293
    },
    "build": {
      "blob": "449d53119fbb9d837d88ca7ebeccabc535a11704",
      "sha256": "35de128bbedff4f41c89a989979e4df2b5a433562732bc852e7c5a9c7233c42f",
      "bytes": 1469
    },
    "target": {
      "blob": "1e2af3a7b0586f7e9b252a9ec15f3f480db3efc5",
      "sha256": "0fd734a53abc45f0537baa337919b919471bc766fd577c6876c7e6cac1b6414e",
      "bytes": 2535
    },
    "master": {
      "blob": "600562ab6b10b74118de74e7876d5a9c24a83fa7",
      "sha256": "b14d36989ba3f0f21f30f422ccc8d22d1555fbfd785f22aa792ba51435301070",
      "bytes": 7094
    },
    "source_cut": {
      "blob": "d253c5fa693dea285f48c27453e0c268a31a891e",
      "sha256": "892b7591d94ae01f270621eb363622db595065ce08fe3f36403cb36784a3e25c",
      "bytes": 166490
    },
    "controller": {
      "blob": "ebb0434776767d6e6b88dcb4b37d109a80c798d3",
      "sha256": "6689d1c0d4a18ab97cd983c96fc02bc1e3e0a129ce0573c9e188ca17798aeca0",
      "bytes": 11733
    },
    "consumers": [
      {
        "module": "P196.Actual196AZeroTagTwoFourteenPhysical",
        "pin": {
          "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658",
          "sha256": "c33b447963864ff95b13bdf42e2812eb9f5f19c975781b3b04b3a89718a9e965",
          "bytes": 11887
        }
      },
      {
        "module": "P196.Actual196AZeroTagTwoFourteenClock",
        "pin": {
          "blob": "645821939f4502caa3e745eae9023e9305ac4385",
          "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
          "bytes": 84595
        }
      }
    ],
    "api": {
      "blob": "6f4f278881d7874416fa93a5f42d94d2e3660422",
      "sha256": "b7507cc7c7ce3079551bf97e2b19894323e6d0dff2917cec86c34d1fefd5267b",
      "bytes": 6588
    }
  }
}
