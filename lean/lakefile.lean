import Lake
open Lake DSL

package «syracuse» where
  -- Formal certification of the autonomous multi-trajectory Syracuse transducer M'

@[default_target]
lean_lib «CyclicTransducer» where
  -- Formal transducer specification and machine-checked verification
