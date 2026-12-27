/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Databases.Dependency.Functional

/-!
# Collected results: functional dependencies
-/

register_result "armstrong-axioms-functional-dependencies" where
  title := "Armstrong's axioms for functional dependencies are sound, and complete when every \
    column has at least two values"
  topic := "database theory"
  original := true
  sources := []
  theorems := [
    Cslib.Database.FunctionalDependency.implies_iff_derivable,
    Cslib.Database.FunctionalDependency.Derivable.implies
  ]
  review := .recorded
  scope := "Independent formulation of the soundness and completeness of Armstrong's axioms for \
    functional dependencies (background: [AbiteboulHullVianu1995], [Armstrong1974]; neither text \
    was consulted and no correspondence with a statement in them is claimed). Finite tables with \
    set semantics over a finite schema with its own value type for each attribute. Reflexivity, \
    augmentation and transitivity are sound for all column types. They are complete for \
    implication over finite tables when every column of the schema has at least two values. \
    Attribute closure, keys, normal forms, lossless joins and the chase are not covered."
