"""Bind the exact repaired source plus unchanged original four whole-source peers."""
from source_repair import verified_historical_source_view, load_literal

def verify_source_peers(C,W,exact,need):
 historical=verified_historical_source_view(C,W,exact,need)
 original=load_literal(W,'reference/source_peer.original.py','original_four_whole_source_peers',exact,need,C)
 original.verify_source_peers(historical,W,exact,need)
