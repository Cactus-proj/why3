.text 

.global main

f:      xorl    %eax, %eax
        testq   %rdi, %rdi
        jle     .L4
.L3:    addq    %rdi, %rax
        subq    $1, %rdi
        jne     .L3
        ret
.L4:    ret

main:   pushq   %rbx
        xorq    %rax, %rax
        popq    %rbx
        ret

