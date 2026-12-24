    // These queues and row supports are transient. Undo restores only ordinary
    // live masks and scalar domains through the existing a/d trail format.
    std::vector<int> pathOwner;

    void initializePaths() {
        require(nv>=20547 && nc>=14279 && nr>=27,"Path lane requires the complete headed prefix");
        pathOwner.assign(nv,-1);
        for(U32 ri=0;ri<114;++ri) {
            const auto &row=p196_path_mapping::rows[ri];
            require(row.phase==2*ri,"Even row phase order");
            auto claim=[&](U32 v){
                require(v<nv,"Mapped path variable index");
                require(pathOwner[v]<0 || pathOwner[v]==int(ri),"A variable occurs in different path rows");
                pathOwner[v]=int(ri);
            };
            for(U32 j=0;j<17;++j) {
                const auto &v=row.cells[j];const auto &ids=row.constraints[j];
                for(U32 x:v)claim(x);
                for(U32 ci:ids)require(ci<12312,"Path must use original physical constraints");
                const auto &l=cons[ids[0]],&h=cons[ids[1]],&s=cons[ids[2]];
                require(l.phase==row.phase && h.phase==row.phase && s.phase==row.phase,"Path phase mapping");
                require(l.kind=="actual_low" && h.kind=="actual_high" && s.kind=="complete_window","Path constraint kinds");
                require(l.vars==std::vector<U32>({v[0],v[1],v[2],v[3]}),"Path low-cell mapping");
                require(h.vars==std::vector<U32>({v[0],v[4],v[5],v[6]}),"Path high-cell mapping");
                require(s.vars==std::vector<U32>({v[2],v[7],v[8]}),"Path actual target mapping");
                if(j<13)require(v[0]==q[row.phase][j],"Path free source column");
                if(j) {
                    const auto &prev=row.cells[j-1];
                    require(prev[3]==v[1] && prev[4]==v[6] && prev[5]==v[7],"Path carry/digit glue");
                }
            }
            for(U32 v:row.left)claim(v);for(U32 v:row.right)claim(v);
            require(row.left[0]==row.cells[0][1] && row.left[1]==row.cells[0][6] &&
                    row.left[2]==row.cells[0][7],"Path left boundary mapping");
            require(row.right[0]==row.cells[16][3] && row.right[1]==row.cells[16][4] &&
                    row.right[2]==row.cells[16][5],"Path right boundary mapping");
            const auto &lp=cons[row.boundaries[0]],&rp=cons[row.boundaries[1]],&ts=cons[row.boundaries[2]];
            require(lp.phase==row.phase && rp.phase==row.phase && ts.phase==row.phase,"Boundary phase mapping");
            require(lp.kind=="highLeft" && rp.kind=="lowHead" && ts.kind=="complete_window","Boundary constraint kinds");
            require(lp.vars==std::vector<U32>({row.left[1],row.left[2]}),"Actual high-left pad variables");
            require(rp.vars==std::vector<U32>({row.right[0],row.right[3]}),"Actual low-head pad variables");
            require(ts.vars==std::vector<U32>({row.right[3],row.right[2],row.right[4]}),"Actual terminal sum variables");
            require(rels[lp.rid].name=="pad_"+std::to_string(row.highLeft[0])+"_"+std::to_string(row.highLeft[1]),"Actual high-left constants");
            require(rels[rp.rid].name=="pad_"+std::to_string(row.lowHead[0])+"_"+std::to_string(row.lowHead[1]),"Actual low-head constants");
        }
    }

    bool propagate(const std::vector<U32> &initial) {
        std::vector<U32> queue(initial);queue.reserve(32768);
        std::vector<std::uint8_t> queued(nc,0);for(U32 ci:queue)queued[ci]=1;
        std::vector<U32> rows;rows.reserve(1024);
        std::array<std::uint8_t,114> rowQueued{};
        auto enqueueRow=[&](U32 v){int ri=pathOwner[v];if(ri>=0 && !rowQueued[ri]){
            rows.push_back(U32(ri));rowQueued[ri]=1;
        }};
        // Initial ordinary neighbors also identify the changed branch variable's
        // row. On root initialization this schedules all114 rows.
        for(U32 ci:initial)for(U32 v:cons[ci].vars)enqueueRow(v);
        std::size_t pos=0,rpos=0;
        while(pos<queue.size() || rpos<rows.size()) {
            // Drain ordinary GAC before each complete-row event.
            while(pos<queue.size()) {
                U32 ci=queue[pos++];queued[ci]=0;
                const auto &c=cons[ci];const auto &rel=rels[c.rid];U128 a=alive[ci];++stats[0];
                for(U32 k=0;k<c.vars.size();++k)a&=supportUnion(c.rid,k,dom[c.vars[k]]);
                if(a==0){++stats[3];failure.present=true;failure.ci=ci;failure.phase=c.phase;failure.kind=c.kind;failure.vars=c.vars;
                    failure.domains.clear();for(U32 v:c.vars)failure.domains.push_back(dom[v]);return false;}
                if(a!=alive[ci]){trail.push_back({true,ci,alive[ci]});alive[ci]=a;}
                for(U32 k=0;k<c.vars.size();++k){U32 v=c.vars[k],d=dom[v],allowed=0,remaining=d;
                    while(remaining){unsigned x=static_cast<unsigned>(__builtin_ctz(remaining));if(rel.masks[k][x]&a)allowed|=U32(1)<<x;remaining&=remaining-1;}
                    if(allowed!=d){require(allowed!=0,"empty support bug");++stats[1];trail.push_back({false,v,d});dom[v]=allowed;
                        for(U32 cj:adj[v])if(cj!=ci&&!queued[cj]){queue.push_back(cj);queued[cj]=1;}
                        enqueueRow(v);
                    }
                }
            }
            if(rpos==rows.size())break;
            U32 ri=rows[rpos++];rowQueued[ri]=0;const auto &row=p196_path_mapping::rows[ri];++stats[0];
            std::vector<p196_even_path::Cell> cells(17);
            for(U32 j=0;j<17;++j)for(U32 k=0;k<9;++k)cells[j][k]=dom[row.cells[j][k]];
            std::array<U32,3> left;std::array<U32,5> right;
            std::array<unsigned,2> highLeft,lowHead;
            for(U32 k=0;k<3;++k)left[k]=dom[row.left[k]];
            for(U32 k=0;k<5;++k)right[k]=dom[row.right[k]];
            for(U32 k=0;k<2;++k){highLeft[k]=row.highLeft[k];lowHead[k]=row.lowHead[k];}
            const auto result=p196_even_path::filter(cells,left,right,highLeft,lowHead);
            if(!result.ok) {
                ++stats[3];failure.present=true;failure.ci=nc+ri;failure.phase=row.phase;
                failure.kind="necessary_even_row_path";failure.vars.clear();failure.domains.clear();
                for(const auto &cell:row.cells)for(U32 v:cell)failure.vars.push_back(v);
                for(U32 v:row.left)failure.vars.push_back(v);for(U32 v:row.right)failure.vars.push_back(v);
                std::sort(failure.vars.begin(),failure.vars.end());
                failure.vars.erase(std::unique(failure.vars.begin(),failure.vars.end()),failure.vars.end());
                for(U32 v:failure.vars)failure.domains.push_back(dom[v]);return false;
            }
            // Fixed first-occurrence order matches the reference Map projection.
            std::vector<std::pair<U32,U32>> projected;
            auto project=[&](U32 v,U32 support){
                require(support && !(support&~dom[v]),"Path support must be a nonempty subset");
                for(const auto &entry:projected)if(entry.first==v){
                    require(entry.second==support,"Aliased path projections disagree");return;
                }
                projected.push_back({v,support});
            };
            for(U32 j=0;j<17;++j)for(U32 k=0;k<9;++k)project(row.cells[j][k],result.cells[j][k]);
            for(U32 k=0;k<3;++k)project(row.left[k],result.left[k]);
            for(U32 k=0;k<5;++k)project(row.right[k],result.right[k]);
            for(const auto &[v,support]:projected)if(support!=dom[v]) {
                ++stats[1];trail.push_back({false,v,dom[v]});dom[v]=support;
                for(U32 ci:adj[v])if(!queued[ci]){queue.push_back(ci);queued[ci]=1;}
                enqueueRow(v);
            }
        }
        return true;
    }
